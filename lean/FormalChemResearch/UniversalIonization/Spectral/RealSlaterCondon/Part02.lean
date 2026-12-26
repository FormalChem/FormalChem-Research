module

public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian SecondPeriod.SlaterTrials
noncomputable section
set_option maxHeartbeats 1200000
namespace Slater
variable {N : ℕ}
open Shell
section
variable {f g : Space → ℝ}
theorem Decays.unit (hf : Decays f) (i : Fin 3) : Decays (U i f) := by
  have hm := hf.1
  refine ⟨by unfold U; fun_prop, fun n => ?_⟩
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 n
  refine ⟨a,A,ha,hA,fun x => ?_⟩
  rw [U, norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (unit_le i x)) (by positivity)) (h x)

theorem Decays.pair (hf : Decays f) (hg : Decays g) :
    Integrable (fun z : Space × Space => f z.1 * g z.2 / ‖z.1-z.2‖) := by
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 0
  obtain ⟨b,B,hb,hB,h'⟩ := hg.2 0
  have hm := hf.1
  have hm' := hg.1
  refine ((integrable_space_repulsion 0 0 ha hb).const_mul (A*B)).mono
    (by apply Measurable.aestronglyMeasurable; fun_prop) (Eventually.of_forall fun z => ?_)
  simp only [pow_zero, one_mul] at h h'
  rw [norm_div, norm_mul, norm_norm]
  conv => rhs; rw [Real.norm_of_nonneg (by unfold radialPrimitive; positivity), ← mul_div_assoc]
  simp only [radialPrimitive, pow_zero, one_mul]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  rw [mul_mul_mul_comm]
  exact mul_le_mul (h z.1) (h' z.2) (norm_nonneg _) (by positivity)

theorem Cadd {h : Space → ℝ} (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    coulomb (fun x => f x + g x) h = coulomb f h + coulomb g h := by
  simp only [coulomb, add_mul, add_div]
  exact integral_add (hf.pair hh) (hg.pair hh)

theorem Cscale (f g : Space → ℝ) (c : ℝ) :
    coulomb (fun x => c * f x) g = c * coulomb f g := by
  simp only [coulomb, mul_assoc, mul_div_assoc, integral_const_mul]

end

open scoped Topology InnerProductSpace

def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem dnorm (x : Space) (hx : x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x + t • axis i‖) (x i / ‖x‖) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (axis i)).const_add x
  simpa [Real.sqrt_sq, norm_nonneg, mul_div_mul_left, axis, EuclideanSpace.inner_single_right]
    using h.norm_sq.sqrt (by simp [hx])

private theorem drad {F G : ℝ → ℝ} (h : ∀ r, HasDerivAt F (r * G r) r)
    (i : Fin 3) (x : Space) :
    HasLineDerivAt ℝ (fun x : Space => F ‖x‖) (x i * G ‖x‖) x (axis i) := by
  unfold HasLineDerivAt
  by_cases hx : x = 0
  · subst x
    have hz : HasDerivAt F 0 0 := by simpa using h 0
    have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.continuousAt (x := (0 : ℝ)) |>.tendsto
    rw [hasDerivAt_iff_tendsto]
    simpa [Function.comp_def, norm_smul, axis] using
      (hasDerivAt_iff_tendsto.mp hz).comp ht
  have hd := (h ‖x‖).comp_of_eq (0 : ℝ) (dnorm x hx i) (by simp)
  refine hd.congr_deriv ?_
  field_simp [norm_ne_zero_iff.mpr hx]

private theorem dcoord {F G : ℝ → ℝ} (h : ∀ r, HasDerivAt F (G r) r)
    (i j : Fin 3) (x : Space) :
    HasLineDerivAt ℝ (X j (fun x => F ‖x‖))
      ((if j = i then 1 else 0) * F ‖x‖ + x j * (x i / ‖x‖ * G ‖x‖)) x (axis i) := by
  unfold HasLineDerivAt X
  have he (t : ℝ) : (x + t • axis i) j = x j + t * (if j = i then 1 else 0) := by
    simp [axis]
  simp_rw [he]
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).continuousWithinAt
        (s := {0}ᶜ) |>.tendsto
    have hd := ((h 0).continuousAt.tendsto.comp ht).const_mul
      (if j = i then (1 : ℝ) else 0)
    simp only [PiLp.zero_apply, norm_zero, zero_mul, add_zero]
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht' : t ≠ 0)
    simp [norm_smul, axis, ht']
  have hd := (h ‖x‖).comp_of_eq (0 : ℝ) (dnorm x hx i) (by simp)
  have hp := (((hasDerivAt_id' (0 : ℝ)).mul_const
    (if j = i then (1 : ℝ) else 0)).const_add (x j)).mul hd
  simpa [Function.comp_def, Pi.mul_def, mul_comm] using! hp

-- A simultaneous translation leaves the Coulomb kernel constant along each line,
-- including lines on the diagonal. Transfer a derivative between the two densities.
private theorem ibp {f g F G : Space → ℝ} (i : Fin 3)
    (hf : Decays f) (hg : Decays g) (hF : Decays F) (hG : Decays G)
    (df : ∀ x, HasLineDerivAt ℝ f (F x) x (axis i))
    (dg : ∀ y, HasLineDerivAt ℝ g (G y) y (axis i)) :
    coulomb F g = -coulomb f G := by
  let v := (axis i,axis i)
  let w (z : Space × Space) := ‖z.1-z.2‖
  have h (a b : Space → ℝ) (ha : Decays a) (hb : Decays b) :
      Integrable (fun z : Space × Space => a z.1 * (b z.2 / w z)) := by
    simpa only [← mul_div_assoc, w] using ha.pair hb
  have d (z : Space × Space) : HasLineDerivAt ℝ
      (fun p : Space × Space => g p.2 / w p) (G z.2 / w z) z v := by
    unfold HasLineDerivAt
    have hw (t : ℝ) : w (z + t • v) = w z := by
      simp [w, v]
    simp_rw [hw]
    exact (show HasDerivAt (fun t : ℝ => g (z.2 + t • axis i)) (G z.2) 0 from dg z.2).div_const (w z)
  let _ : (volume : Measure (Space × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have H := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : Space × Space => f z.1) (f' := fun z => F z.1)
    (g := fun z => g z.2 / w z) (g' := fun z => G z.2 / w z) (v := v)
    (h F g hF hg) (h f G hf hG) (h f g hf hg) (fun z _ => df z.1) (fun z _ => d z)
  change (∫ z : Space × Space, f z.1 * (G z.2 / w z)) =
    -∫ z : Space × Space, F z.1 * (g z.2 / w z) at H
  simpa only [coulomb, w, ← mul_div_assoc, neg_neg] using congrArg Neg.neg H.symm

private theorem Csum {ι : Type} [Fintype ι] (f : ι → Space → ℝ) {g : Space → ℝ}
    (hf : ∀ i, Decays (f i)) (hg : Decays g) :
    (∑ i, coulomb g (f i)) = coulomb g (fun x => ∑ i, f i x) := by
  simp only [coulomb, Finset.mul_sum, Finset.sum_div]
  exact (integral_finsetSum _ (fun i _ => hg.pair (hf i))).symm

private theorem rotate (e : Space ≃ₗᵢ[ℝ] Space) (f g : Space → ℝ) :
    coulomb f g = coulomb (f ∘ e) (g ∘ e) := by
  let T := e.toHomeomorph.toMeasurableEquiv
  have h : MeasurePreserving (T.prodCongr T) := e.measurePreserving.prod e.measurePreserving
  unfold coulomb
  rw [← h.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change f (e z.1) * g (e z.2) / ‖e z.1 - e z.2‖ = _
  rw [← map_sub, e.norm_map]
  rfl

def Iso (f : Space → ℝ) : Prop := ∀ (e : Space ≃ₗᵢ[ℝ] Space) x, f (e x) = f x
theorem Iso.R (n : ℕ) (a : ℚ) : Iso (R n a) := by
  intro e x
  simp [Slater.R]

private theorem rotate_X {f g : Space → ℝ} (hf : Iso f) (hg : Iso g)
    (i j : Fin 3) :
    coulomb (X i f) (X i g) = coulomb (X j f) (X j g) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have he (x : Space) : e x i = x j := by
    change x ((Equiv.swap i j).symm i) = x j
    simp
  rw [rotate e]
  simp only [Function.comp_def, X, he, hf e, hg e]
  rfl

theorem sq_norm (x : Space) : ∑ i, x i ^ 2 = ‖x‖^2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm

theorem s_p {f g : Space → ℝ} (hf : Decays f) (hg : Decays g)
    (if' : Iso f) (ig : Iso g) (i : Fin 3) :
    coulomb f (X i (X i g)) = coulomb f (fun x => ‖x‖^2 * g x) / 3 := by
  have h (j : Fin 3) : coulomb f (X j (X j g)) = coulomb f (X i (X i g)) := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [rotate e]
    simp only [Function.comp_def, X, he, if' e, ig e]
    rfl
  have e := Csum (fun j => X j (X j g)) (fun j => (hg.coord j).coord j) hf
  have he (x : Space) : ∑ j, X j (X j g) x = ‖x‖^2 * g x := by
    simp only [X, ← mul_assoc, ← sq, ← Finset.sum_mul, sq_norm]
  simp_rw [h, he] at e
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at e
  linarith only [e]

theorem CaddR {f g h : Space → ℝ} (hf : Decays f) (hg : Decays g) (hh : Decays h) :
    coulomb h (fun x => f x + g x) = coulomb h f + coulomb h g := by
  rw [coulomb_flip, Cadd hf hg hh, coulomb_flip f, coulomb_flip g]

theorem CscaleR (f g : Space → ℝ) (c : ℝ) :
    coulomb f (fun x => c * g x) = c * coulomb f g := by
  rw [coulomb_flip, Cscale, coulomb_flip]

private theorem Cquad {f g : Space → ℝ} (hf : Decays f) (hg : Decays g) :
    coulomb (fun x => f x + g x) (fun x => f x + g x) +
      coulomb (fun x => f x - g x) (fun x => f x - g x) =
    2 * coulomb f f + 2 * coulomb g g := by
  have hm := hg.scale (-1)
  simp only [show (fun x => f x - g x) = fun x => f x + -1*g x by
    funext x; ring, Cadd hf hg (hf.add hg), Cadd hf hm (hf.add hm),
    CaddR hf hg hf, CaddR hf hg hg, CaddR hf hm hf, CaddR hf hm hm, Cscale, CscaleR]
  ring

-- Polarization along the two diagonals of a coordinate plane determines the
-- direct and exchange components of the fourth moment tensor.
private theorem diagonal_rotation {f : Space → ℝ} (hf : Iso f) (i j : Fin 3) (hij : i ≠ j)
    (s : ℝ) (hs : s^2 = 1) :
    let a := X i (X i f)
    let b := X j (X j f)
    let c := X i (X j f)
    let v := fun x => a x + b x + s*(2*c x)
    coulomb v v = 4 * coulomb a a := by
  let u := axis i + s • axis j
  have hn : ‖u‖^2 = 2 := by
    unfold u
    rw [norm_add_sq_real]
    simp [axis, norm_smul, hs, EuclideanSpace.inner_single_left, hij]
    norm_num
  let v := ‖u‖ • axis i
  let e := (ℝ ∙ (u - v))ᗮ.reflection
  have he : e u = v := Submodule.reflection_sub (by simp [v, axis, norm_smul])
  have hx (x : Space) : ‖u‖ * e x i = x i + s * x j := by
    have h := e.inner_map_map u x
    rw [he] at h
    simpa [v, u, axis, inner_add_left, real_inner_smul_left,
      EuclideanSpace.inner_single_left] using h
  let a := X i (X i f)
  have hv : (fun x => a x + X j (X j f) x + s*(2*X i (X j f) x)) =
      fun x => 2 * (a ∘ e) x := by
    funext x
    simp only [Function.comp_def, a, X, hf e]
    have h := congrArg (fun z : ℝ => z ^ 2) (hx x)
    dsimp only at h
    rw [mul_pow, hn, add_sq, mul_pow, hs] at h
    linear_combination -f x * h
  dsimp only
  rw [hv, Cscale, CscaleR, ← rotate]
  ring

private theorem diagonal_identity {f : Space → ℝ} (hf : Decays f) (hi : Iso f)
    {i j : Fin 3} (hij : i ≠ j) :
    coulomb (X i (X i f)) (X i (X i f)) =
    coulomb (X i (X i f)) (X j (X j f)) + 2 * coulomb (X i (X j f)) (X i (X j f)) := by
  let a := X i (X i f)
  let b := X j (X j f)
  let c := X i (X j f)
  have ha : Decays a := (hf.coord i).coord i
  have hb : Decays b := (hf.coord j).coord j
  have hc : Decays c := (hf.coord j).coord i
  have he : coulomb b b = coulomb a a := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j i)
    have he (x : Space) : e x j = x i := by
      change x ((Equiv.swap j i).symm j) = x i
      simp
    rw [rotate e]
    simp only [Function.comp_def, b, a, X, he, hi e]
    rfl
  have he₁ := diagonal_rotation hi i j hij 1 (by norm_num)
  have he₂ := diagonal_rotation hi i j hij (-1) (by norm_num)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at he₁ he₂
  have h := Cquad (ha.add hb) (hc.scale 2)
  rw [he₁, he₂, Cadd ha hb (ha.add hb), CaddR ha hb ha, CaddR ha hb hb, he,
    coulomb_flip b a, Cscale, CscaleR] at h
  change coulomb a a = coulomb a b + 2 * coulomb c c
  linarith only [h]

-- For n = 0, 1 this is a decaying primitive of r^(n+1) exp(-a r).
def H (n : ℕ) (a : ℚ) (r : ℝ) : ℝ :=
  -(a:ℝ)⁻¹ * radialPrimitive (n+1) a r +
    (if n = 0 then -((a:ℝ)⁻¹^2) * radialPrimitive 0 a r
     else -(2*(a:ℝ)⁻¹^2) * radialPrimitive 1 a r +
          -(2*(a:ℝ)⁻¹^3) * radialPrimitive 0 a r)

def anti (n : ℕ) (a : ℚ) (x : Space) := H n a ‖x‖

private theorem anti_decay (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (anti n a) := by
  unfold anti H
  by_cases he : n = 0 <;> simp only [he, ↓reduceIte]
  · exact ((decay_R _ ha).scale _).add ((decay_R _ ha).scale _)
  exact ((decay_R _ ha).scale _).add (((decay_R _ ha).scale _).add ((decay_R _ ha).scale _))

private theorem anti_iso (n : ℕ) (a : ℚ) : Iso (anti n a) := by
  intro e x
  simp [anti]

private theorem H_deriv (n : ℕ) (hn : n ≤ 1) {a : ℚ} (ha : 0 < a) (r : ℝ) :
    HasDerivAt (H n a) (r * radialPrimitive n a r) r := by
  have h : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd := fun k (c : ℝ) => (radialPrimitive_deriv k a r).const_mul c
  interval_cases n
  · convert (hd 1 (-(a:ℝ)⁻¹)).add (hd 0 (-((a:ℝ)⁻¹^2))) using 1
    · rfl
    simp [radialSlope, radialPrimitive]
    field_simp
    ring
  · convert (hd 2 (-(a:ℝ)⁻¹)).add
      ((hd 1 (-(2*(a:ℝ)⁻¹^2))).add (hd 0 (-(2*(a:ℝ)⁻¹^3)))) using 1
    · rfl
    norm_num [radialSlope, radialPrimitive]
    field_simp
    ring

private theorem direction_sum (x : Space) : ∑ i, x i * (x i / ‖x‖) = ‖x‖ := by
  simp only [← mul_div_assoc, ← sq, ← Finset.sum_div, sq_norm]
  by_cases h : x = 0
  · simp [h]
  field_simp [norm_ne_zero_iff.mpr h]

def slope (n : ℕ) (a : ℚ) (x : Space) := radialSlope n a ‖x‖

private theorem slope_decay (n : ℕ) {a : ℚ} (ha : 0 < a) : Decays (slope n a) :=
  ((decay_R _ ha).scale _).sub ((decay_R _ ha).scale _)

def dX (n : ℕ) (a : ℚ) (i j : Fin 3) (x : Space) :=
  (if j = i then 1 else 0) * R n a x + X j (U i (slope n a)) x

private theorem decay_dX (n : ℕ) {a : ℚ} (ha : 0 < a) (i j : Fin 3) :
    Decays (dX n a i j) :=
  ((decay_R _ ha).scale _).add (((slope_decay n ha).unit i).coord j)

private theorem div_X (n : ℕ) (a : ℚ) (x : Space) :
    ∑ i, dX n a i i x = ((n:ℝ) + 3) * R n a x + -(a:ℝ) * R (n+1) a x := by
  simp only [dX, X, U, ite_true, one_mul, Finset.sum_add_distrib, ← mul_assoc,
    ← Finset.sum_mul, direction_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, slope, radialSlope, R, radialPrimitive]
  cases n <;> simp only [Nat.succ_sub_one, Nat.cast_zero, pow_succ] <;> ring

-- Contract one derivative with the corresponding Cartesian coordinate.
private theorem dipole (n m : ℕ) (hn : n ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    (i : Fin 3) :
    3 * coulomb (X i (R n a)) (X i (R m b)) =
      -(((m:ℝ)+3) * coulomb (anti n a) (R m b) +
        -(b:ℝ) * coulomb (anti n a) (R (m+1) b)) := by
  have h (j : Fin 3) := ibp j (anti_decay n ha) ((decay_R m hb).coord j)
    ((decay_R n ha).coord j) (decay_dX m hb j j) (drad (H_deriv n hn ha) j)
    (dcoord (radialPrimitive_deriv m b) j j)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  simp_rw [fun j => rotate_X (Iso.R n a) (Iso.R m b) j i] at e
  rw [Finset.sum_neg_distrib, Csum _ (fun j => decay_dX m hb j j) (anti_decay n ha)] at e
  simp_rw [div_X] at e
  rw [CaddR ((decay_R m hb).scale _) ((decay_R (m+1) hb).scale _) (anti_decay n ha),
    CscaleR, CscaleR] at e
  simpa using e

private theorem times_coord {f : Space → ℝ} (i j : Fin 3) {x : Space} {v : ℝ}
    (h : HasLineDerivAt ℝ f v x (axis i)) :
    HasLineDerivAt ℝ (X j f) ((if j = i then 1 else 0)*f x + x j * v) x (axis i) := by
  unfold HasLineDerivAt X
  have he (t : ℝ) : (x + t • axis i) j = x j + t * (if j = i then 1 else 0) := by
    simp [axis]
  simp_rw [he]
  unfold HasLineDerivAt at h
  convert (((hasDerivAt_id' (0 : ℝ)).mul_const
    (if j = i then (1 : ℝ) else 0)).const_add (x j)).mul h using 1
  simp

-- The second contraction gives the quadrupole trace in terms of dipoles.
private theorem quadrupole_trace {a : ℚ} (ha : 0 < a) (j : Fin 3) :
    let f := R 0 a
    let g := anti 0 a
    (∑ i, coulomb (X i (X j f)) (X i (X j f))) =
      -coulomb g (X j (X j f)) -
      coulomb (X j g) (fun x => 4 * X j f x + -(a:ℝ) * X j (R 1 a) x) := by
  intro f g
  let D (i : Fin 3) (x : Space) := X j f x + X i (dX 0 a i j) x
  have hf : Decays f := decay_R _ ha
  have hg : Decays g := anti_decay _ ha
  have hd (i : Fin 3) : Decays (D i) :=
    (hf.coord j).add ((decay_dX 0 ha i j).coord i)
  have h (i : Fin 3) : (if j = i then (1 : ℝ) else 0) * coulomb g (X i (X j f)) +
      coulomb (X i (X j f)) (X i (X j f)) = -coulomb (X j g) (D i) := by
    let t : ℝ := if j = i then 1 else 0
    have he (x : Space) : HasLineDerivAt ℝ (X j g) (t*g x + X i (X j f) x) x (axis i) := by
      have hh := times_coord i j (drad (H_deriv 0 (by decide) ha) i x)
      convert hh using 1
      · rfl
      change t * g x + x i * (x j * f x) = t * g x + x j * (x i * f x)
      ring
    have he' (x : Space) : HasLineDerivAt ℝ (X i (X j f)) (D i x) x (axis i) := by
      have hh := times_coord i i (dcoord (radialPrimitive_deriv 0 a) i j x)
      simpa only [ite_true, one_mul] using! hh
    rw [← Cscale, ← Cadd (hg.scale t) ((hf.coord j).coord i) ((hf.coord j).coord i)]
    exact ibp i (hg.coord j) ((hf.coord j).coord i) ((hg.scale t).add ((hf.coord j).coord i))
      (hd i) he he'
  have he (x : Space) : ∑ i, D i x = 4 * X j f x + -(a:ℝ) * X j (R 1 a) x := by
    have hx (i : Fin 3) : D i x = X j f x + (if j = i then X j f x else 0) +
        x i * (x i / ‖x‖) * (x j * slope 0 a x) := by
      unfold D dX X U f
      split
      next hji => rw [hji]; ring
      ring
    simp only [hx, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, direction_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp [X, f, slope, radialSlope, R, radialPrimitive]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Csum D hd (hg.coord j)] at hs
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, he] at hs
  linarith only [hs]

private theorem quadrupole {a : ℚ} (ha : 0 < a) (i j : Fin 3) (hne : i ≠ j) :
    let f := R 0 a
    let A := coulomb (X j (X j f)) (X j (X j f))
    let B := coulomb (X i (X j f)) (X i (X j f))
    let D := coulomb (X i (X i f)) (X j (X j f))
    let T := ∑ k, coulomb (X k (X j f)) (X k (X j f))
    A = D + 2 * B ∧ T = A + 2 * B ∧
      A + 2 * D = coulomb (R 2 a) (R 2 a) / 3 := by
  intro f A B D T
  have hf : Decays f := decay_R _ ha
  have hi : Iso f := Iso.R _ _
  have hd (k : Fin 3) (h : k ≠ j) :
      coulomb (X k (X k f)) (X j (X j f)) = D ∧
      coulomb (X k (X j f)) (X k (X j f)) = B := by
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k i)
    have he (x : Space) : e x k = x i := by
      change x ((Equiv.swap k i).symm k) = x i
      simp
    have he' (x : Space) : e x j = x j := by
      change x ((Equiv.swap k i).symm j) = x j
      simp [Equiv.swap_apply_of_ne_of_ne h.symm hne.symm]
    constructor <;> rw [rotate e] <;>
      simp only [D, B, Function.comp_def, X, he, he', hi e] <;> rfl
  have sum (F : Fin 3 → ℝ) (c : ℝ) (h : ∀ k, k ≠ j → F k = c) :
      ∑ k, F k = F j + 2*c := by
    rw [← Finset.add_sum_erase _ F (Finset.mem_univ j),
      Finset.sum_congr rfl (fun k hk => h k (Finset.mem_erase.mp hk).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨?_, sum _ B (fun k h => (hd k h).2), ?_⟩
  · have h := diagonal_identity hf hi hne.symm
    have hc : X j (X i f) = X i (X j f) := by funext x; unfold X; ring
    rw [hc, coulomb_flip (X j (X j f)) (X i (X i f))] at h
    exact h
  · have hr (x : Space) : ‖x‖^2 * f x = R 2 a x := by simp [R,f,radialPrimitive]
    have he := s_p (decay_R 2 ha) hf (Iso.R _ _) hi j
    simp_rw [hr] at he
    rw [← he, coulomb_flip, ← sum (fun k => coulomb (X k (X k f)) (X j (X j f)))
      D (fun k h => (hd k h).1)]
    simp_rw [fun k => coulomb_flip (X k (X k f)) (X j (X j f))]
    rw [Csum _ (fun k => (hf.coord k).coord k) ((hf.coord j).coord j)]
    simp only [X, ← mul_assoc, ← sq, ← Finset.sum_mul, sq_norm, hr]

def area : ℝ := 4 * Real.pi

def shell (i j : ℕ) (a b : ℚ) : ℚ :=
  triangular (i+1) (j+2) a b + triangular (j+1) (i+2) b a

def dip (i j : ℕ) (a b : ℚ) : ℚ :=
  triangular (i+1) (j+4) a b + triangular (j+1) (i+4) b a

def quad (a : ℚ) : ℚ := 2 * triangular 1 6 a a

theorem Crad (n m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (R n a) (R m b) = area^2 * ↑(shell n m a b) := by
  exact (integral_prod _ ((decay_R n ha).pair (decay_R m hb))).trans (space_repulsion n m ha hb)

private theorem Canti0 (m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (anti 0 a) (R m b) = area^2 *
      ↑(-a⁻¹ * shell 1 m a b + -(a⁻¹^2) * shell 0 m a b) := by
  have he : anti 0 a = fun x => -(a:ℝ)⁻¹ * R 1 a x + -((a:ℝ)⁻¹^2) * R 0 a x := rfl
  rw [he, Cadd ((decay_R 1 ha).scale _) ((decay_R 0 ha).scale _) (decay_R _ hb),
    Cscale, Cscale, Crad _ _ ha hb, Crad _ _ ha hb]
  push_cast
  ring

private theorem Canti1 (m : ℕ) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    coulomb (anti 1 a) (R m b) = area^2 *
      ↑((-a⁻¹ * shell 2 m a b +
        (-(2*a⁻¹^2) * shell 1 m a b + -(2*a⁻¹^3) * shell 0 m a b)) : ℚ) := by
  have he : anti 1 a = fun x => -(a:ℝ)⁻¹ * R 2 a x +
      (-(2*(a:ℝ)⁻¹^2) * R 1 a x + -(2*(a:ℝ)⁻¹^3) * R 0 a x) := rfl
  rw [he, Cadd ((decay_R 2 ha).scale _) (((decay_R 1 ha).scale _).add
    ((decay_R 0 ha).scale _)) (decay_R _ hb),
    Cadd ((decay_R 1 ha).scale _) ((decay_R 0 ha).scale _) (decay_R _ hb)]
  simp only [Cscale, Crad _ _ ha hb]
  push_cast
  ring

private theorem dip_algebra0 (m : ℕ) (hm : m ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    -(((m:ℚ)+3) * (-a⁻¹ * shell 1 m a b + -(a⁻¹^2) * shell 0 m a b) +
        -b * (-a⁻¹ * shell 1 (m+1) a b + -(a⁻¹^2) * shell 0 (m+1) a b)) =
      dip 0 m a b / 3 := by
  interval_cases m <;>
    norm_num [shell, dip, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
      add_comm b a] <;> field_simp <;> ring

set_option maxHeartbeats 5000000 in
private theorem dip_algebra1 (m : ℕ) (hm : m ≤ 1) {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    let v (k : ℕ) := -a⁻¹ * shell 2 k a b +
      (-(2*a⁻¹^2) * shell 1 k a b + -(2*a⁻¹^3) * shell 0 k a b);
    -(((m:ℚ)+3) * v m + -b * v (m+1)) = dip 1 m a b / 3 := by
  interval_cases m <;>
    norm_num [shell, dip, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
      add_comm b a] <;> field_simp <;> ring

theorem Cdip (n m : ℕ) (hn : n ≤ 1) (hm : m ≤ 1) {a b : ℚ}
    (ha : 0 < a) (hb : 0 < b) (i : Fin 3) :
    coulomb (X i (R n a)) (X i (R m b)) = area^2 * ↑(dip n m a b) / 9 := by
  have h := dipole n m hn ha hb i
  interval_cases n
  · rw [Canti0 _ ha hb, Canti0 _ ha hb] at h
    have e := congrArg (fun x : ℚ => (x : ℝ)) (dip_algebra0 m hm ha hb)
    push_cast at h e
    linear_combination h / 3 + area^2 / 3 * e
  · rw [Canti1 _ ha hb, Canti1 _ ha hb] at h
    have e := congrArg (fun x : ℚ => (x : ℝ)) (dip_algebra1 m hm ha hb)
    dsimp only at e
    push_cast at h e
    linear_combination h / 3 + area^2 / 3 * e

private theorem trace_algebra {a : ℚ} (ha : 0 < a) :
    -(-a⁻¹ * shell 1 2 a a + -(a⁻¹^2) * shell 0 2 a a)/3 -
      (4 * (-a⁻¹ * (dip 1 0 a a/9) + -(a⁻¹^2) * (dip 0 0 a a/9)) +
        -a * (-a⁻¹ * (dip 1 1 a a/9) + -(a⁻¹^2) * (dip 0 1 a a/9))) =
      shell 2 2 a a/9 + 2*quad a/45 := by
  norm_num [shell, dip, quad, triangular, List.range_succ, moment, Nat.factorial, Nat.choose,
    ← two_mul]
  field_simp
  ring

private theorem CantiDip (m : ℕ) (hm : m ≤ 1) {a : ℚ} (ha : 0 < a) (i : Fin 3) :
    coulomb (X i (anti 0 a)) (X i (R m a)) =
      area^2 * ↑((-a⁻¹ * (dip 1 m a a / 9) + -(a⁻¹^2) * (dip 0 m a a / 9)) : ℚ) := by
  have he : X i (anti 0 a) = fun x =>
      -(a:ℝ)⁻¹ * X i (R 1 a) x + -((a:ℝ)⁻¹^2) * X i (R 0 a) x := by
    funext x
    change x i * (-(a:ℝ)⁻¹ * R 1 a x + -((a:ℝ)⁻¹^2) * R 0 a x) = _
    unfold X
    ring
  rw [he, Cadd (((decay_R 1 ha).coord i).scale _) (((decay_R 0 ha).coord i).scale _)
    ((decay_R _ ha).coord i), Cscale, Cscale,
    Cdip 1 m (by decide) hm ha ha, Cdip 0 m (by decide) hm ha ha]
  push_cast
  ring

private theorem Ctrace {a : ℚ} (ha : 0 < a) (j : Fin 3) :
    (∑ i, coulomb (X i (X j (R 0 a))) (X i (X j (R 0 a)))) =
      area^2 * (↑(shell 2 2 a a)/9 + 2*↑(quad a)/45) := by
  have ht := quadrupole_trace ha j
  have hr : (fun x => ‖x‖^2 * R 0 a x) = R 2 a := by funext x; simp [R,radialPrimitive]
  dsimp only at ht
  rw [ht, s_p (anti_decay 0 ha) (decay_R 0 ha) (anti_iso _ _) (Iso.R _ _), hr,
    Canti0 _ ha ha,
    CaddR (((decay_R 0 ha).coord j).scale _) (((decay_R 1 ha).coord j).scale _)
      ((anti_decay 0 ha).coord j), CscaleR, CscaleR, CantiDip 0 (by decide) ha,
    CantiDip 1 (by decide) ha]
  have e := congrArg (fun x : ℚ => (x : ℝ)) (trace_algebra ha)
  push_cast at e ⊢
  linear_combination area^2 * e

-- Each unnormalized Cartesian p density has a 1/3 angular factor. The two
-- factors explain the 1/9 in the monopole and the 1/75 = (3/25)/9 in exchange.
theorem Cpp_ne {a : ℚ} (ha : 0 < a) {i j : Fin 3} (h : i ≠ j) :
    let f := R 0 a
    coulomb (X i (X i f)) (X j (X j f)) =
      area^2 * (↑(shell 2 2 a a)/9 - 2*↑(quad a)/225) ∧
    coulomb (X i (X j f)) (X i (X j f)) = area^2 * ↑(quad a)/75 ∧
    coulomb (X j (X j f)) (X j (X j f)) =
      area^2 * (↑(shell 2 2 a a)/9 + 4*↑(quad a)/225) := by
  obtain ⟨h₁,h₂,h₃⟩ := quadrupole ha i j h
  rw [Ctrace ha j] at h₂
  rw [Crad _ _ ha ha] at h₃
  dsimp only
  constructor
  · linarith only [h₁,h₂,h₃]
  constructor <;> linarith only [h₁,h₂,h₃]

def scaled (c : ℝ) (u : Orbital) : Orbital :=
  ⟨fun x => c * u.f x, fun d x => c * u.df d x⟩

theorem Regular.scaled {u : Orbital} (hu : Regular u) (c : ℝ) :
    Regular (Slater.scaled c u) := by
  simp only [Slater.scaled, Regular, Complex.ofReal_mul]
  refine ⟨hu.1.const_mul _, fun d => (hu.2.1 d).const_mul _, ?_⟩
  intro d φ hφ hc
  simp only [mul_assoc, integral_const_mul, hu.2.2 d φ hφ hc, mul_neg]

def difference (u v : Orbital) : Orbital :=
  ⟨fun x => u.f x - v.f x, fun d x => u.df d x - v.df d x⟩

theorem Regular.diff {u v : Orbital} (hu : Regular u) (hv : Regular v) :
    Regular (difference u v) := by
  simp only [difference, Regular, Complex.ofReal_sub]
  refine ⟨hu.1.sub hv.1, fun d => (hu.2.1 d).sub (hv.2.1 d), ?_⟩
  intro d φ hφ hc
  simp only [sub_mul]
  have ht := test_deriv_memLp hφ hc (EuclideanSpace.single d 1)
  rw [integral_sub, integral_sub, hu.2.2 d φ hφ hc, hv.2.2 d φ hφ hc]
  · ring
  · exact (hu.2.1 d).integrable_mul (test_memLp hφ hc)
  · exact (hv.2.1 d).integrable_mul (test_memLp hφ hc)
  · exact hu.1.integrable_mul ht
  · exact hv.1.integrable_mul ht

def radialOrb (n : ℕ) (a : ℚ) : Orbital :=
  ⟨R n a, fun d x => slope n a x * (x d / ‖x‖)⟩

theorem regular_radial (n : ℕ) {a : ℚ} (ha : 0 < a) : Regular (radialOrb n a) :=
  have h : 0 < (a : ℝ) := by exact_mod_cast ha
  ⟨slater_memLp n h, slaterGradient_memLp n h, slater_weakDerivative n h⟩

def cartesian (a : ℚ) (i : Fin 3) : Orbital :=
  ⟨X i (R 0 a), fun d => dX 0 a d i⟩

theorem Decays.mem {f : Space → ℝ} (hf : Decays f) :
    MemLp (fun x => (f x : ℂ)) 2 := by
  obtain ⟨a,A,ha,hA,h⟩ := hf.2 0
  refine ((slater_memLp 0 ha).const_mul (A:ℂ)).mono
    ((Complex.continuous_ofReal.measurable.comp hf.1).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  simpa only [slaterOrbital, radialPrimitive, norm_mul, pow_zero, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hA,
    Real.norm_of_nonneg (Real.exp_pos _).le] using h x

theorem regular_p {a : ℚ} (ha : 0 < a) (i : Fin 3) : Regular (cartesian a i) := by
  have hf := ((decay_R 0 ha).coord i).mem
  have hd := fun d => (decay_dX 0 ha d i).mem
  refine ⟨hf, hd, ?_⟩
  intro d φ hφ hc
  let f := (cartesian a i).f
  let g := (cartesian a i).df d
  let v := axis d
  have h₁ : ∀ x, HasLineDerivAt ℝ (fun x => (f x : ℂ)) (g x : ℂ) x v :=
    fun x => HasDerivAt.ofReal_comp (show HasDerivAt (fun t : ℝ => f (x + t • v)) (g x) 0
      from dcoord (radialPrimitive_deriv 0 a) d i x)
  have h₂ : ∀ x, HasLineDerivAt ℝ (fun x => (φ x : ℂ))
      (Complex.ofReal (lineDeriv ℝ φ x v)) x v := fun x =>
    HasDerivAt.ofReal_comp (show HasDerivAt (fun t : ℝ => φ (x + t • v))
      (lineDeriv ℝ φ x v) 0 from
        (((hφ.differentiable (by simp)) x).lineDifferentiableAt (v := v)).hasLineDerivAt)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) (v := v)
    (f := fun x => (f x : ℂ)) (f' := fun x => (g x : ℂ))
    (g := fun x => (φ x : ℂ)) (g' := fun x => Complex.ofReal (lineDeriv ℝ φ x v))
    ((hd d).integrable_mul (test_memLp hφ hc)) (hf.integrable_mul (test_deriv_memLp hφ hc v))
    (hf.integrable_mul (test_memLp hφ hc)) (fun x _ => h₁ x) (fun x _ => h₂ x)

def Eval {X : Type} [MeasureSpace X] (f : X → ℝ) (v : ℝ) : Prop :=
  Integrable f ∧ (∫ x, f x) = v

section
variable {X : Type} [MeasureSpace X] {f g : X → ℝ} {r t : ℝ}

theorem Eval.add (hf : Eval f r) (hg : Eval g t) :
    Eval (fun x => f x + g x) (r + t) :=
  ⟨hf.1.fun_add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

theorem Eval.scale (hf : Eval f r) (k : ℝ) :
    Eval (fun x => k * f x) (k * r) :=
  ⟨hf.1.const_mul k, by rw [integral_const_mul, hf.2]⟩

theorem Eval.eq (hf : Eval f r) (h : ∀ x, f x = g x) (e : r = t) : Eval g t := by
  rwa [← funext h, ← e]

end

theorem prodR (i j : ℕ) (t u : ℚ) (x : Space) :
    R i t x * R j u x = R (i+j) (t+u) x := by
  simp only [R, radialPrimitive_mul, Rat.cast_add]

theorem massR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (R i t) (area * (moment (i+2) t : ℝ)) := by
  have h := space_moment i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold area moment
  push_cast
  rw [mul_div_assoc]

theorem nuclearR (i : ℕ) {t : ℚ} (ht : 0 < t) :
    Eval (fun x => R i t x / ‖x‖) (area * (moment (i+1) t : ℝ)) := by
  have h := space_moment_div_norm i (show 0 < (t : ℝ) by exact_mod_cast ht)
  refine ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h.trans ?_⟩
  unfold area moment
  push_cast
  rw [mul_div_assoc]
def projected (a b : ℚ) :=
  difference (radialOrb 1 b) (scaled (projection a b) (radialOrb 0 a))

theorem reg_proj {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : Regular (projected a b) :=
  (regular_radial 1 hb).diff ((regular_radial 0 ha).scaled _)

def orbitalMass (u : Orbital) := ∫ x, u.f x ^ 2

theorem s_sq (a b : ℚ) (x : Space) :
    (projected a b).f x ^ 2 =
    (R 2 (b+b) x + (-2 * (projection a b : ℝ)) * R 1 (a+b) x) +
      (projection a b : ℝ)^2 * R 0 (a+a) x := by
  change (R 1 b x - (projection a b : ℝ) * R 0 a x)^2 = _
  rw [← prodR 1 1 b b, ← prodR 0 1 a b, ← prodR 0 0 a a]
  ring

theorem mass_s {a : ℚ} (ha : 0 < a) :
    orbitalMass (radialOrb 0 a) = area * ↑(overlap (core a) (core a) 2) := by
  simp only [orbitalMass, radialOrb, sq, prodR]
  rw [(massR 0 (add_pos ha ha)).2]
  simp [overlap, core]

theorem nuc_s {a : ℚ} (ha : 0 < a) :
    nuclear (radialOrb 0 a) = area * ↑(overlap (core a) (core a) 1) := by
  simp only [nuclear, radialOrb, sq, prodR]
  rw [(nuclearR 0 (add_pos ha ha)).2]
  simp [overlap, core]

theorem mass_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    orbitalMass (projected a b) = area * ↑(overlap (valence a b) (valence a b) 2) := by
  let c : ℝ := projection a b
  have e := ((massR 2 (add_pos hb hb)).add ((massR 1 (add_pos ha hb)).scale (-2*c))).add
    ((massR 0 (add_pos ha ha)).scale (c^2))
  exact (e.eq (g := fun x => (projected a b).f x ^ 2) (fun x => (s_sq a b x).symm)
    (t := area * ↑(overlap (valence a b) (valence a b) 2)) (by
      norm_num [overlap, valence, c, add_comm b a]; ring)).2

theorem nuc_v {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    nuclear (projected a b) = area * ↑(overlap (valence a b) (valence a b) 1) := by
  let c : ℝ := projection a b
  have e := ((nuclearR 2 (add_pos hb hb)).add ((nuclearR 1 (add_pos ha hb)).scale (-2*c))).add
    ((nuclearR 0 (add_pos ha ha)).scale (c^2))
  exact (e.eq (g := fun x => (projected a b).f x ^ 2 / ‖x‖)
    (fun x => by rw [s_sq]; unfold c; ring)
    (t := area * ↑(overlap (valence a b) (valence a b) 1)) (by
      norm_num [overlap, valence, c, add_comm b a]; ring)).2

theorem kinetic_rad {u : Orbital} (hu : Regular u)
    (v : Space → ℝ) (h : ∀ d x, u.df d x = v x * (x d / ‖x‖)) :
    kinetic u = ∫ x, v x ^ 2 := by
  have hg (d : Fin 3) : Integrable fun x => u.df d x ^ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      (hu.2.1 d).norm.integrable_sq
  rw [kinetic, ← integral_finsetSum _ (fun d _ => hg d)]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Space) 0] with x hx
  simp only [h, mul_pow, div_pow, ← Finset.mul_sum, ← Finset.sum_div, sq_norm,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)), mul_one]

def kin (l : List Primitive) (k : ℕ) :=
  overlap (derivative l) (derivative l) 0 + ((k:ℚ) * (k+1)) * overlap l l 0

theorem kin_s {a : ℚ} (ha : 0 < a) :
    kinetic (radialOrb 0 a) = area * ↑(kin (core a) 0) := by
  rw [kinetic_rad (regular_radial 0 ha) (slope 0 a) (fun _ _ => rfl)]
  have he (x : Space) : slope 0 a x ^ 2 = (a:ℝ)^2 * R 0 (a+a) x := by
    rw [← prodR 0 0 a a]
    simp [slope, radialSlope, R]
    ring
  simp_rw [he, integral_const_mul, (massR 0 (add_pos ha ha)).2]
  have hk : kin (core a) 0 = a^2 * moment 2 (a+a) := by
    norm_num [kin,core,derivative,overlap,moment,Nat.factorial]
    field_simp
    ring
  rw [hk]
  push_cast
  ring

end Slater
end
end AtomicIonization.Unconditional
