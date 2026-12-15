import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearCubeOrbitals
import Conjectures.UniversalIonization.Stage9Unconditional67.Scales

namespace W4Ionization.Unconditional.Screening.Refined.Box
open OAI.CoulombAtom MeasureTheory Real _root_.W4Ionization.Unconditional.Cube
open private splitCoord splitCoord_mp splitCoord_single product_mem integral_prod3
  from Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearCubeOrbitals
noncomputable section
set_option maxHeartbeats 1200000

-- Keep the radial side short, but use the transverse area of the annulus.
def start (r : ℝ) (i : Fin 3) := if i = 0 then 101*r/100 else -3*r/10
def mult (i : Fin 3) : ℕ := if i = 0 then 1 else 6
def side (r : ℝ) (i : Fin 3) := (mult i : ℝ) * r / 10
def trial (r : ℝ) (k : Mode3) : Slater.Orbital where
  f x := ∏ i, mode (start r i) (side r i) (k i) (x i)
  df d x := ∏ i, if i = d then dmode (start r i) (side r i) (k i) (x i)
    else mode (start r i) (side r i) (k i) (x i)

variable {r x : ℝ}

theorem side_pos (hr : 0 < r) (i : Fin 3) : 0 < side r i := by
  unfold side mult
  split <;> positivity

-- Tensor the one-dimensional weak derivative with the other two modes,
-- using the same coordinate splitting and Lebesgue measure as Cube.
theorem regular (hr : 0 < r) (k : Mode3) : Slater.Regular (trial r k) := by
  let f (i : Fin 3) (x : ℝ) := (mode (start r i) (side r i) (k i) x : ℂ)
  let g (i : Fin 3) (x : ℝ) := (dmode (start r i) (side r i) (k i) x : ℂ)
  have hf (i) : MemLp (f i) 2 := mode_mem _ _ _
  have hg (i) : MemLp (g i) 2 := dmode_mem _ _ _
  refine ⟨?_,fun d => ?_,fun d => ?_⟩
  · simp only [trial,Complex.ofReal_prod]
    exact (product_mem f hf).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin 3))
  · let v (i : Fin 3) (x : ℝ) := if i = d then g i x else f i x
    have hv (i) : MemLp (v i) 2 := by
      by_cases h : i = d
      · simpa only [v,h,ite_true] using hg d
      simpa only [v,ite_eq_right h] using hf i
    simp only [trial,Complex.ofReal_prod,apply_ite Complex.ofReal]
    exact (product_mem v hv).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin 3))
  let t := fun x : Fin 2 → ℝ => ∏ j, f (d.succAbove j) (x j)
  have ht : MemLp t 2 := product_mem (fun j => f (d.succAbove j)) (fun _ => hf _)
  have hw : IsWeakDerivative 1 (f d) (g d) := mode_weak (side_pos hr d) _ _
  have he := (hw.tensor_left (hf d) (hg d) ht).pullback (splitCoord d)
    (splitCoord_mp d) (splitCoord_single d)
  have h1 (x : Space) : ((trial r k).f x : ℂ) =
      f d (splitCoord d x).1 * t (splitCoord d x).2 := by
    simp only [trial]
    rw [Fin.prod_univ_succAbove _ d,Complex.ofReal_mul,Complex.ofReal_prod]
    rfl
  have h2 (x : Space) : ((trial r k).df d x : ℂ) =
      g d (splitCoord d x).1 * t (splitCoord d x).2 := by
    simp only [trial]
    rw [Fin.prod_univ_succAbove _ d]
    simp only [ite_true,Fin.succAbove_ne,ite_false,Complex.ofReal_mul,Complex.ofReal_prod]
    rfl
  simp_rw [h1,h2]
  exact he

theorem overlap (hr : 0 < r) (k j : Mode3) :
    (∫ x, (trial r k).f x * (trial r j).f x) = if k = j then 1 else 0 := by
  simp only [trial,← Finset.prod_mul_distrib]
  rw [integral_prod3 (fun i x => mode (start r i) (side r i) (k i) x *
    mode (start r i) (side r i) (j i) x)]
  simp_rw [mode_pair (side_pos hr _)]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem kinetic (hr : 0 < r) (k : Mode3) :
    Slater.kinetic (trial r k) = ∑ i, freq (side r i) (k i)^2 := by
  refine Finset.sum_congr rfl fun d _ => ?_
  let f (i : Fin 3) (x : ℝ) :=
    (if i = d then dmode (start r i) (side r i) (k i) x else mode (start r i) (side r i) (k i) x)^2
  simp only [trial,← Finset.prod_pow]
  rw [integral_prod3 f,Finset.prod_eq_single d]
  · simpa only [f,ite_true] using dmode_sq (side_pos hr d) (start r d) (k d)
  · intro i _ hi
    simp only [f,ite_eq_right hi,sq,mode_pair (side_pos hr i),ite_true]
  simp


theorem box (k : Mode3) {x : Space} (hx : (trial r k).f x ≠ 0) (i : Fin 3) :
    x i ∈ Set.Ioc (start r i) (start r i + side r i) := by
  by_contra h
  apply hx
  simp only [trial,mode]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Set.indicator_of_notMem h _

theorem support (hr : 0 < r) (k : Mode3) {y : Space} (hy : (trial r k).f y ≠ 0) :
    r + r/100 < ‖y‖ ∧ ‖y‖ < 6*r/5 := by
  have h0 := box k hy 0
  have h1 := box k hy 1
  have h2 := box k hy 2
  norm_num [start,side,mult] at h0 h1 h2
  have hh : y 0 ≤ ‖y‖ := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0)
  refine ⟨by linarith only [h0.1,hh],?_⟩
  have hb (v b : ℝ) (hl : -b ≤ v) (hu : v ≤ b) : v^2 ≤ b^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ b+v by linarith only [hl])]
  have hb0 := hb (y 0) (111*r/100) (by linarith) (by linarith)
  have hb1 := hb (y 1) (3*r/10) (by linarith) (by linarith)
  have hb2 := hb (y 2) (3*r/10) (by linarith) (by linarith)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [hb0,hb1,hb2,sq_pos_of_pos hr]

theorem modes {Z : ℕ} (hx : 0 < x) (hl : 50 ≤ x^3) (hz : (Z:ℝ) = x^42) :
    ∃ k : Fin Z ↪ Mode3, ∀ j i, ((k j i + 1 : ℕ) : ℝ) ≤ (mult i : ℝ)*(8/25*x^14) := by
  let m := ⌈31/100*x^14⌉₊
  have hm : 31/100*x^14 ≤ (m:ℝ) := Nat.le_ceil _
  have hh : 100 ≤ x^14 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/2) (scale_min hx hl) 14]
  have hm' : (m:ℝ) ≤ 8/25*x^14 := by
    linarith only [hh,Nat.ceil_lt_add_one (by positivity : 0 ≤ 31/100*x^14)]
  have hc : Z ≤ 36*m^3 := by
    have h : (Z:ℝ) ≤ 36*(m:ℝ)^3 := by
      linarith only [hz,pow_le_pow_left₀ (by positivity) hm 3,pow_nonneg hx.le 42]
    exact_mod_cast h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin Z) (β := ∀ i : Fin 3, Fin (mult i * m)) (by
      rw [Fintype.card_fin,Fintype.card_pi,Fin.prod_univ_three]
      norm_num [mult]
      convert hc using 1
      ring)
  refine ⟨⟨fun j i => (e j i).val,fun j l h => e.injective ?_⟩,fun j i => ?_⟩
  · exact funext fun i => Fin.ext (congrFun h i)
  · have h : (((e j i).val + 1 : ℕ) : ℝ) ≤ (mult i : ℝ) * m := by
      exact_mod_cast (e j i).isLt
    exact h.trans (mul_le_mul_of_nonneg_left hm' (by positivity))

theorem family {Z : ℕ} (hx : 0 < x) (hl : 50 ≤ x^3) (hz : (Z:ℝ) = x^42) (hr : 0 < r) :
    ∃ v : Fin Z → Slater.Orbital, (∀ j, Slater.Regular (v j)) ∧
      Slater.Orthonormal v (fun _ => 0) ∧
      (∀ j y, (v j).f y ≠ 0 → r + r/100 < ‖y‖ ∧ ‖y‖ < 6*r/5) ∧
      ∀ j, Slater.kinetic (v j)/2 ≤ 154*x^28/r^2 := by
  obtain ⟨k,hk⟩ := modes hx hl hz
  refine ⟨fun j => trial r (k j),fun j => regular hr _,?_,fun j _ hy => support hr (k j) hy,?_⟩
  · intro i j _
    simp only [overlap hr,k.injective.eq_iff]
  intro j
  have hπ : π^2 ≤ 10 := by nlinarith only [pi_lt_d4,pi_pos]
  have hf (i : Fin 3) : freq (side r i) (k j i)^2 ≤ 512/5 * x^28/r^2 := by
    have hm : 0 < (mult i : ℝ) := by unfold mult; split <;> norm_num
    have h := mul_le_mul (pow_le_pow_left₀ (by positivity) (hk j i) 2) hπ
      (sq_nonneg π) (sq_nonneg _)
    unfold freq side
    rw [div_pow,mul_pow]
    field_simp
    linarith only [h]
  rw [kinetic hr,Fin.sum_univ_three]
  refine (div_le_div_of_nonneg_right (add_le_add (add_le_add (hf 0) (hf 1)) (hf 2))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  field_simp
  norm_num

end
end W4Ionization.Unconditional.Screening.Refined.Box
