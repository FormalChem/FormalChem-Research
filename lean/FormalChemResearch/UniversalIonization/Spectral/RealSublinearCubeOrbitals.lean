module

public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Cube
open MeasureTheory OAI.CoulombAtom Real
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1500000

/-- The mode numbered k has k+1 half waves in the interval. -/
def freq (L : ℝ) (k : ℕ) := ((k+1 : ℕ) : ℝ) * π / L

def wave (a L : ℝ) (k : ℕ) (x : ℝ) :=
  √(2/L) * sin (freq L k * (x-a))

def slope (a L : ℝ) (k : ℕ) (x : ℝ) :=
  √(2/L) * cos (freq L k * (x-a)) * freq L k

def mode (a L : ℝ) (k : ℕ) := (Set.Ioc a (a+L)).indicator (wave a L k)
def dmode (a L : ℝ) (k : ℕ) := (Set.Ioc a (a+L)).indicator (slope a L k)

variable {L : ℝ}

private theorem freq_end (hL : 0 < L) (k : ℕ) :
    freq L k * L = ((k+1 : ℕ) : ℝ) * π := div_mul_cancel₀ _ hL.ne'

private theorem cos_integral (a : ℝ) {c : ℝ} (hc : sin (c*L) = 0) :
    (∫ x in a..a+L, cos (c*(x-a))) = if c = 0 then L else 0 := by
  by_cases hz : c = 0
  · simp [hz]
  rw [intervalIntegral.integral_comp_sub_right (fun x => cos (c*x)) a, sub_self,
    add_sub_cancel_left,intervalIntegral.integral_comp_mul_left cos hz, integral_cos]
  simp [hz,hc]

private theorem wave_pair (hL : 0 < L) (a : ℝ) (k j : ℕ) :
    (∫ x in a..a+L, wave a L k x * wave a L j x) = if k = j then 1 else 0 := by
  let c := freq L k - freq L j
  let b := freq L k + freq L j
  have hc : sin (c * L) = 0 := by
    unfold c
    rw [sub_mul,freq_end hL,freq_end hL,sin_sub,sin_nat_mul_pi,sin_nat_mul_pi]
    ring
  have hb : sin (b * L) = 0 := by
    unfold b
    rw [add_mul,freq_end hL,freq_end hL,sin_add,sin_nat_mul_pi,sin_nat_mul_pi]
    ring
  have hbp : 0 < b := by unfold b freq; positivity
  have hcz : c = 0 ↔ k = j := by
    unfold c freq
    rw [sub_eq_zero,div_left_inj₀ hL.ne',mul_left_inj' pi_pos.ne']
    simp
  have he (x : ℝ) : wave a L k x * wave a L j x =
      (1/L)*(cos (c*(x-a))-cos (b*(x-a))) := by
    unfold wave c b
    rw [sub_mul, add_mul,← two_mul_sin_mul_sin]
    linear_combination sin (freq L k * (x-a))*sin (freq L j * (x-a)) *
      Real.sq_sqrt (by positivity : 0 ≤ 2/L)
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    cos_integral a hc,cos_integral a hb,ite_eq_right hbp.ne',if_congr hcz rfl rfl]
  split <;> simp [hL.ne']

theorem mode_pair (hL : 0 < L) (a : ℝ) (k j : ℕ) :
    (∫ x, mode a L k x * mode a L j x) = if k = j then 1 else 0 := by
  have he : (fun x => mode a L k x * mode a L j x) =
      (Set.Ioc a (a+L)).indicator (fun x => wave a L k x * wave a L j x) := by
    funext x
    simp only [mode,Set.indicator]
    split <;> simp
  rw [he,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a+L),wave_pair hL]

theorem dmode_sq (hL : 0 < L) (a : ℝ) (k : ℕ) :
    (∫ x, dmode a L k x ^ 2) = freq L k ^ 2 := by
  have he : (fun x => dmode a L k x ^ 2) =
      (Set.Ioc a (a+L)).indicator
        (fun x => (2/L-wave a L k x * wave a L k x)*freq L k ^ 2) := by
    funext x
    simp only [dmode,Set.indicator]
    split
    · unfold slope wave
      rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
      have ht := Real.sin_sq_add_cos_sq (freq L k * (x-a))
      rw [show ∀ s : ℝ, √(2/L)*s*(√(2/L)*s) = 2/L*s^2 by
        intro s; rw [← sq,mul_pow, Real.sq_sqrt (by positivity)]]
      linear_combination (2/L*freq L k ^ 2)*ht
    simp
  rw [he,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a+L),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _),
    wave_pair hL,intervalIntegral.integral_const,smul_eq_mul, add_sub_cancel_left,ite_eq_left rfl]
  field_simp
  ring

private theorem zero_extension (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun x => Complex.ofReal ((Set.Ioc a (a+L)).indicator f x)) 2 := by
  have h : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Set.Ioc a (a+L))) :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp hf).aestronglyMeasurable).mpr
      (((Complex.continuous_ofReal.comp hf).norm.pow 2).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  refine ((memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr h).ae_eq ?_
  exact ae_of_all _ fun x => by by_cases h : x ∈ Set.Ioc a (a+L) <;> simp [h]

theorem mode_mem (a L : ℝ) (k : ℕ) : MemLp (fun x => (mode a L k x : ℂ)) 2 :=
  zero_extension (L := L) (f := wave a L k) a (by unfold wave; fun_prop)

theorem dmode_mem (a L : ℝ) (k : ℕ) : MemLp (fun x => (dmode a L k x : ℂ)) 2 :=
  zero_extension (L := L) (f := slope a L k) a (by unfold slope; fun_prop)

theorem mode_weak (hL : 0 < L) (a : ℝ) (k : ℕ) :
    IsWeakDerivative 1 (fun x => (mode a L k x : ℂ)) (fun x => (dmode a L k x : ℂ)) := by
  intro φ hφ _
  have hw (x : ℝ) : HasDerivAt (wave a L k) (slope a L k x) x := by
    unfold wave slope
    simpa only [mul_one,mul_assoc] using
      (((hasDerivAt_id' x).sub_const a).const_mul (freq L k)).sin.const_mul (√(2/L))
  have hp (x : ℝ) : HasDerivAt φ (lineDeriv ℝ φ x 1) x := by
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
    exact (hφ.differentiable (by simp) x).hasDerivAt
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := a+L) (fun x _ => hw x) (fun x _ => hp x)
    (Continuous.intervalIntegrable (by unfold slope; fun_prop) _ _)
    ((show Continuous (fun x => lineDeriv ℝ φ x 1) by
      have he : (fun x => lineDeriv ℝ φ x 1) = fun x => fderiv ℝ φ x 1 := by
        funext x
        exact (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [he]
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const).intervalIntegrable _ _)
  have hz : wave a L k a = 0 := by simp [wave]
  have hz' : wave a L k (a+L) = 0 := by
    rw [wave,add_sub_cancel_left,freq_end hL,sin_nat_mul_pi,mul_zero]
  rw [hz,hz',zero_mul,zero_mul,sub_zero,zero_sub] at hh
  have cut (f g : ℝ → ℝ) :
      (∫ x, (Set.Ioc a (a+L)).indicator f x * g x) = ∫ x in a..a+L, f x * g x := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a+L),
      ← integral_indicator measurableSet_Ioc]
    simp only [Set.indicator_mul_left]
  simp only [mode,dmode,← Complex.ofReal_mul,integral_complex_ofReal,cut,hh,Complex.ofReal_neg]


abbrev Mode3 := Fin 3 → ℕ

def lower (r : ℝ) (d : Fin 3) := if d = 0 then 17*r/16 else -r/16

def orbital (r : ℝ) (k : Mode3) : Slater.Orbital where
  f x := ∏ i, mode (lower r i) (r/8) (k i) (x i)
  df d x := ∏ i, if i = d then dmode (lower r i) (r/8) (k i) (x i)
    else mode (lower r i) (r/8) (k i) (x i)

def splitCoord (d : Fin 3) : Space ≃L[ℝ] ℝ × (Fin 2 → ℝ) :=
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ) :=
    { (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) d).toEquiv with
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).trans e.toContinuousLinearEquiv

theorem splitCoord_mp (d : Fin 3) : MeasurePreserving (splitCoord d) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) d).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

theorem splitCoord_single (d : Fin 3) :
    splitCoord d (EuclideanSpace.single d 1) = (1,0) := by
  apply Prod.ext
  · change (EuclideanSpace.single d (1:ℝ)) d = 1
    simp
  funext i
  change (EuclideanSpace.single d (1:ℝ)) (d.succAbove i) = 0
  simp [Fin.succAbove_ne]

theorem product_mem {ι : Type} [Fintype ι] (f : ι → ℝ → ℂ)
    (hf : ∀ i, MemLp (f i) 2) : MemLp (fun x : ι → ℝ => ∏ i, f i (x i)) 2 := by
  have hm (i : ι) : AEStronglyMeasurable (fun x : ι → ℝ => f i (x i)) volume :=
    (hf i).aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure ℝ)) i)
  apply (memLp_two_iff_integrable_sq_norm
    (Finset.aestronglyMeasurable_fun_prod _ (fun i _ => hm i))).mpr
  simp only [norm_prod,← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun i x => ‖f i x‖^2)
    (μ := fun _ => volume) (fun i => (hf i).norm.integrable_sq)

theorem regular {r : ℝ} (hr : 0 < r) (k : Mode3) : Slater.Regular (orbital r k) := by
  let f (i : Fin 3) (x : ℝ) := (mode (lower r i) (r/8) (k i) x : ℂ)
  let g (i : Fin 3) (x : ℝ) := (dmode (lower r i) (r/8) (k i) x : ℂ)
  have hf (i) : MemLp (f i) 2 := mode_mem _ _ _
  have hg (i) : MemLp (g i) 2 := dmode_mem _ _ _
  refine ⟨?_,fun d => ?_,fun d => ?_⟩
  · simp only [orbital,Complex.ofReal_prod]
    exact (product_mem f hf).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin 3))
  · let v (i : Fin 3) (x : ℝ) := if i = d then g i x else f i x
    have hv (i) : MemLp (v i) 2 := by
      by_cases h : i = d
      · simpa only [v,h,ite_true] using hg d
      simpa only [v,ite_eq_right h] using hf i
    simp only [orbital,Complex.ofReal_prod,apply_ite Complex.ofReal]
    exact (product_mem v hv).comp_measurePreserving (PiLp.volume_preserving_ofLp (Fin 3))
  let t := fun x : Fin 2 → ℝ => ∏ j, f (d.succAbove j) (x j)
  have ht : MemLp t 2 := product_mem (fun j => f (d.succAbove j)) (fun _ => hf _)
  have hw : IsWeakDerivative 1 (f d) (g d) := mode_weak (by positivity) _ _
  have he := (hw.tensor_left (hf d) (hg d) ht).pullback (splitCoord d)
    (splitCoord_mp d) (splitCoord_single d)
  have h1 (x : Space) : ((orbital r k).f x : ℂ) =
      f d (splitCoord d x).1 * t (splitCoord d x).2 := by
    simp only [orbital]
    rw [Fin.prod_univ_succAbove _ d,Complex.ofReal_mul,Complex.ofReal_prod]
    rfl
  have h2 (x : Space) : ((orbital r k).df d x : ℂ) =
      g d (splitCoord d x).1 * t (splitCoord d x).2 := by
    simp only [orbital]
    rw [Fin.prod_univ_succAbove _ d]
    simp only [ite_true,Fin.succAbove_ne,ite_false,Complex.ofReal_mul,Complex.ofReal_prod]
    rfl
  simp_rw [h1,h2]
  exact he

theorem integral_prod3 (f : Fin 3 → ℝ → ℝ) :
    (∫ x : Space, ∏ i, f i (x i)) = ∏ i, ∫ x, f i x := by
  rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.integral_comp']
  exact integral_fintype_prod_volume_eq_prod f

theorem overlap {r : ℝ} (hr : 0 < r) (k j : Mode3) :
    (∫ x, (orbital r k).f x * (orbital r j).f x) = if k = j then 1 else 0 := by
  simp only [orbital,← Finset.prod_mul_distrib]
  rw [integral_prod3 (fun i x => mode (lower r i) (r/8) (k i) x *
    mode (lower r i) (r/8) (j i) x)]
  simp_rw [mode_pair (by positivity : 0 < r/8)]
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem kinetic {r : ℝ} (hr : 0 < r) (k : Mode3) :
    Slater.kinetic (orbital r k) = ∑ i, freq (r/8) (k i)^2 := by
  refine Finset.sum_congr rfl fun d _ => ?_
  let f (i : Fin 3) (x : ℝ) :=
    (if i = d then dmode (lower r i) (r/8) (k i) x else mode (lower r i) (r/8) (k i) x)^2
  simp only [orbital,← Finset.prod_pow]
  rw [integral_prod3 f,Finset.prod_eq_single d]
  · simpa only [f,ite_true] using dmode_sq (by positivity : 0 < r/8) (lower r d) (k d)
  · intro i _ hi
    simp only [f,ite_eq_right hi,sq,mode_pair (by positivity : 0 < r/8),ite_true]
  simp


theorem box {r : ℝ} (k : Mode3) {x : Space} (hx : (orbital r k).f x ≠ 0) (i : Fin 3) :
    x i ∈ Set.Ioc (lower r i) (lower r i + r/8) := by
  by_contra h
  apply hx
  simp only [orbital,mode]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact Set.indicator_of_notMem h _

theorem support {r : ℝ} (hr : 0 < r) (k : Mode3) {x : Space}
    (hx : (orbital r k).f x ≠ 0) :
    17*r/16 < ‖x‖ ∧ ‖x‖ < 6*r/5 := by
  have h0 := box k hx 0
  have h1 := box k hx 1
  have h2 := box k hx 2
  norm_num [lower] at h0 h1 h2
  refine ⟨h0.1.trans_le ((le_abs_self _).trans ?_),?_⟩
  · simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hb (y b : ℝ) (hl : -b ≤ y) (hh : y ≤ b) : y^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ b+y by linarith only [hl])]
  have hb0 := hb (x 0) (19*r/16) (by linarith) (by linarith)
  have hb1 := hb (x 1) (r/16) (by linarith) (by linarith)
  have hb2 := hb (x 2) (r/16) (by linarith) (by linarith)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp only [Real.norm_eq_abs,sq_abs]
  linarith only [hb0,hb1,hb2,sq_pos_of_pos hr]

def sideCount (Z : ℕ) := ⌈(Z:ℝ)^((1:ℝ)/3)⌉₊

theorem modes (Z : ℕ) :
    ∃ m : Fin Z ↪ Mode3, ∀ j i, m j i + 1 ≤ sideCount Z := by
  have hh : Z ≤ (sideCount Z)^3 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg Z) ((1:ℝ)/3))
      (Nat.le_ceil _) 3
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)] at h
    norm_num at h
    exact_mod_cast h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := Fin Z) (β := Fin 3 → Fin (sideCount Z)) (by simpa [Fintype.card_fun] using hh)
  refine ⟨⟨fun j i => (e j i).val,fun j l h => e.injective ?_⟩,fun j i => (e j i).isLt⟩
  exact funext fun i => Fin.ext (congrFun h i)

theorem kinetic_bound {Z : ℕ} (hZ : 1 ≤ Z) {r : ℝ} (hr : 0 < r)
    (k : Mode3) (hk : ∀ i, k i + 1 ≤ sideCount Z) :
    Slater.kinetic (orbital r k) / 2 ≤ 3840 * (Z:ℝ)^((2:ℝ)/3) / r^2 := by
  let y := (Z:ℝ)^((1:ℝ)/3)
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hy : 1 ≤ y := Real.one_le_rpow hz (by norm_num)
  have hq : y^2 = (Z:ℝ)^((2:ℝ)/3) := by
    unfold y
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
    norm_num
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hpi : π^2 ≤ 10 := by nlinarith only [pi_lt_d4,pi_pos]
  have hf (i : Fin 3) : freq (r/8) (k i)^2 ≤ 2560*y^2/r^2 := by
    have h1 : ((k i + 1 : ℕ) : ℝ) ≤ 2*y := calc
      _ ≤ (sideCount Z : ℝ) := by exact_mod_cast hk i
      _ ≤ y+1 := (Nat.ceil_lt_add_one hp.le).le
      _ ≤ 2*y := by linarith only [hy]
    unfold freq
    rw [div_pow,mul_pow]
    have h2 := mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2) hpi
      (sq_nonneg π) (sq_nonneg _)
    field_simp
    linarith only [h2]
  rw [kinetic hr,← hq,Fin.sum_univ_three]
  exact (div_le_div_of_nonneg_right (add_le_add (add_le_add (hf 0) (hf 1)) (hf 2))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem family {Z : ℕ} (hZ : 1 ≤ Z) {r : ℝ} (hr : 0 < r) :
    ∃ u : Fin Z → Slater.Orbital,
      (∀ i, Slater.Regular (u i)) ∧ Slater.Orthonormal u (fun _ => 0) ∧
      (∀ i x, (u i).f x ≠ 0 → 17*r/16 < ‖x‖ ∧ ‖x‖ < 6*r/5) ∧
      (∀ i, Slater.kinetic (u i)/2 ≤ 3840 * (Z:ℝ)^((2:ℝ)/3) / r^2) ∧
      (∑ i, Slater.kinetic (u i)/2) + π^2*(2*Z)/(8*(r/16)^2) ≤
        4480 * (Z:ℝ)^((5:ℝ)/3) / r^2 := by
  obtain ⟨m,hm⟩ := modes Z
  refine ⟨fun i => orbital r (m i), fun i => regular hr _, ?_,
    fun i _ hx => support hr (m i) hx, fun i => kinetic_bound hZ hr _ (hm i),?_⟩
  · intro i j _
    simp only [overlap hr,m.injective.eq_iff]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => kinetic_bound hZ hr _ (hm i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hz : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hy : 1 ≤ (Z:ℝ)^((2:ℝ)/3) := Real.one_le_rpow hz (by norm_num)
  have hpi : π^2 ≤ 10 := by nlinarith only [pi_lt_d4,pi_pos]
  have ha := hpi.trans (show (10:ℝ) ≤ 10*(Z:ℝ)^((2:ℝ)/3) by linarith only [hy])
  refine (add_le_add hsum le_rfl).trans ?_
  rw [show (5:ℝ)/3 = 2/3+1 by norm_num,Real.rpow_add_one (by positivity : (Z:ℝ) ≠ 0)]
  field_simp
  linarith only [ha]

end
end AtomicIonization.Unconditional.Cube
