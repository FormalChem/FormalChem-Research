import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Conjectures.LJCrystallization.Lean.LJBochnerKernel
import Conjectures.LJCrystallization.Lean.LJMod36AtomicCert

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set LJBochnerKernel
open scoped Topology BigOperators

noncomputable section

namespace LJ2DAnalyticBridgeAndUniqueness

/-! ## Radial Fourier inversion -/

private def atom (z : ℂ) (x : Point2) : ℂ :=
  Complex.exp (-Real.pi * z * (‖x‖ : ℂ) ^ 2)

private def phase (x ξ : Point2) : ℝ := 2 * Real.pi * inner ℝ x ξ

private theorem inv_param_pos {z : ℂ} (hz : 0 < z.re) :
    0 < ((Real.pi : ℂ) * z⁻¹).re := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos Real.pi_pos (div_pos hz (Complex.normSq_pos.mpr hn))

private theorem atom_int {z : ℂ} (hz : 0 < z.re) :
    Integrable (atom z⁻¹) := by
  unfold atom
  simpa [neg_mul] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (inv_param_pos hz) 0 (0 : Point2)

private theorem phase_atom_int {z : ℂ} (hz : 0 < z.re) (c : ℂ) (x : Point2) :
    Integrable (fun ξ => c * atom z⁻¹ ξ * Complex.exp ((phase x ξ : ℂ) * Complex.I)) := by
  apply (((atom_int hz).const_mul c).mul_bdd (c := 1))
  · unfold phase
    fun_prop
  · exact Eventually.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le

/-- Inverse Fourier transform of a complex radial Gaussian with the positive phase convention. -/
theorem complex_gaussian_inversion {z : ℂ} (hz : 0 < z.re) (x : Point2) :
    (∫ ξ : Point2, (z⁻¹ * Complex.exp (-Real.pi * z⁻¹ * (‖ξ‖ : ℂ) ^ 2)) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x ξ : ℂ))) =
      Complex.exp (-Real.pi * z * (‖x‖ : ℂ) ^ 2) := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  simp_rw [mul_assoc z⁻¹, ← Complex.exp_add]
  rw [integral_const_mul]
  simp_rw [show -(Real.pi : ℂ) * z⁻¹ = -((Real.pi : ℂ) * z⁻¹) by ring]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (inv_param_pos hz)]
  norm_num [Fintype.card_fin]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show (Real.pi : ℂ) / (Real.pi * z⁻¹) = z by field_simp]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  congr 1
  rw [mul_pow, Complex.I_sq]
  field_simp
  ring

theorem gaussian_atom_cosine_inversion (c z : ℂ) (hz : 0 < z.re) :
    Integrable (fun ξ : Point2 =>
      (c * z⁻¹ * Complex.exp (-Real.pi * z⁻¹ * (‖ξ‖ : ℂ) ^ 2)).re) ∧
    ∀ x : Point2, (c * Complex.exp (-Real.pi * z * (‖x‖ : ℂ) ^ 2)).re =
      ∫ ξ, (c * z⁻¹ * Complex.exp (-Real.pi * z⁻¹ * (‖ξ‖ : ℂ) ^ 2)).re *
        Real.cos (2 * Real.pi * inner ℝ x ξ) := by
  refine ⟨((atom_int hz).const_mul (c * z⁻¹)).re, ?_⟩
  intro x
  let A := fun ξ => c * z⁻¹ * atom z⁻¹ ξ
  let F := fun (v ξ : Point2) => A ξ * Complex.exp ((phase v ξ : ℂ) * Complex.I)
  have hi (v) : Integrable (F v) := phase_atom_int hz _ v
  have hF (v) : ∫ ξ, F v ξ = c * atom z v := by
    have he (ξ) : F v ξ = c * ((z⁻¹ * atom z⁻¹ ξ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ v ξ : ℂ))) := by
      dsimp [F, A, phase]
      push_cast
      ring_nf
    simp_rw [he, integral_const_mul]
    exact congrArg (c * ·) (complex_gaussian_inversion hz v)
  have hval (v) : (∫ ξ, (F v ξ).re) = (c * atom z v).re := by
    exact (integral_re (hi v)).trans (congrArg Complex.re (hF v))
  have hpair (ξ) : (F x ξ).re + (F (-x) ξ).re = 2 * ((A ξ).re * Real.cos (phase x ξ)) := by
    have hneg : phase (-x) ξ = -phase x ξ := by simp [phase]
    simp only [F, hneg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    ring
  have h := congrArg (fun t : Point2 → ℝ => ∫ ξ, t ξ) (funext hpair)
  have hix : Integrable (fun ξ => (F x ξ).re) := (hi x).re
  have hin : Integrable (fun ξ => (F (-x) ξ).re) := (hi (-x)).re
  rw [integral_add hix hin, hval, hval, integral_const_mul] at h
  have he : atom z (-x) = atom z x := by simp [atom]
  rw [he] at h
  change (c * atom z x).re = ∫ ξ, (A ξ).re * Real.cos (phase x ξ)
  linarith

def wTilde (Cpos Cneg α : ℝ) : ℝ := Cpos * α ^ 5 - Cneg * α ^ 2

def V_long (Cpos Cneg : ℝ) (x : Point2) : ℝ :=
  ∫ α in Ioo (0 : ℝ) 1, wTilde Cpos Cneg α * Real.exp (-Real.pi * α * ‖x‖ ^ 2)

def W_short (Cpos Cneg : ℝ) (ξ : Point2) : ℝ :=
  ∫ β in Ioi (1 : ℝ), (wTilde Cpos Cneg β⁻¹ / β) * Real.exp (-Real.pi * β * ‖ξ‖ ^ 2)

private def heat (α : ℝ) (ξ : Point2) : ℝ :=
  α⁻¹ * Real.exp (-Real.pi * α⁻¹ * ‖ξ‖ ^ 2)

private theorem heat_pair {α : ℝ} (hα : 0 < α) :
    Integrable (heat α) ∧ ∀ x : Point2, Real.exp (-Real.pi * α * ‖x‖ ^ 2) =
      ∫ ξ, heat α ξ * Real.cos (phase x ξ) := by
  unfold heat
  have h := gaussian_atom_cosine_inversion 1 (α : ℂ) hα
  simpa only [one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re, heat, phase] using h

private def laplaceKernel (A B α : ℝ) (ξ : Point2) : ℝ := wTilde A B α * heat α ξ

private theorem short_as_alpha (A B : ℝ) (ξ : Point2) :
    W_short A B ξ = ∫ α in Ioo (0 : ℝ) 1, laplaceKernel A B α ξ := by
  have hset : (fun α : ℝ => α⁻¹) '' Ioo (0 : ℝ) 1 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (one_lt_inv₀ hu.1).mpr hu.2
    · intro ht
      exact ⟨t⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans ht), inv_lt_one_of_one_lt₀ ht⟩, inv_inv t⟩
  unfold W_short
  rw [← hset, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α hα => (hasDerivAt_inv hα.1.ne').hasDerivWithinAt) inv_injective.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro α hα
  simp only [smul_eq_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg α)),
    inv_inv, laplaceKernel, heat]
  field_simp [hα.1.ne']

private theorem laplaceKernel_integrable (A B : ℝ) :
    Integrable (Function.uncurry (laplaceKernel A B))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  have hM : Measurable (Function.uncurry (laplaceKernel A B)) := by
    unfold Function.uncurry laplaceKernel wTilde heat
    fun_prop
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    exact ((heat_pair hα.1).1.const_mul (wTilde A B α))
  · apply ((show Continuous (fun α => |wTilde A B α|) by unfold wTilde; fun_prop
      ).integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self |>.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with α hα
    have h0 := (heat_pair hα.1).2 0
    simp [phase] at h0
    have hh (ξ) : 0 ≤ heat α ξ := mul_nonneg (inv_nonneg.mpr hα.1.le) (Real.exp_pos _).le
    simp only [Function.uncurry_apply_pair, laplaceKernel, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hh _), integral_const_mul, ← h0, mul_one]

theorem W_short_integrable (A B : ℝ) : Integrable (W_short A B) := by
  simpa only [funext (short_as_alpha A B), Function.uncurry_apply_pair] using (laplaceKernel_integrable A B).integral_prod_right

theorem laplace_split_cosine_inversion (A B : ℝ) (x : Point2) :
    V_long A B x = ∫ ξ, W_short A B ξ * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
  let K α ξ := laplaceKernel A B α ξ * Real.cos (phase x ξ)
  have hi : Integrable (Function.uncurry K) ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
    apply (laplaceKernel_integrable A B).mul_bdd (c := 1)
    · exact (show Continuous (fun p : ℝ × Point2 => Real.cos (phase x p.2))
        by unfold phase; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun p => Real.abs_cos_le_one _
  calc
    _ = ∫ α in Ioo (0 : ℝ) 1, ∫ ξ, K α ξ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro α hα
      simp only [K, laplaceKernel, mul_assoc, integral_const_mul, ← (heat_pair hα.1).2]
    _ = ∫ ξ, ∫ α in Ioo (0 : ℝ) 1, K α ξ := integral_integral_swap hi
    _ = _ := by simp only [short_as_alpha, K, integral_mul_const, phase]

theorem physical_laplace_split_inversion (ℓ : ℝ) :
    Integrable (fun ξ : Point2 => LJMod36AtomicCert.Wshort ℓ ‖ξ‖) ∧
    ∀ x : Point2, LJMod36AtomicCert.Vlong ℓ ‖x‖ =
      ∫ ξ : Point2, LJMod36AtomicCert.Wshort ℓ ‖ξ‖ * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
  let A := Real.pi^6 / (120*ℓ^12)
  let B := Real.pi^3 / ℓ^6
  refine ⟨W_short_integrable A B, fun x => ?_⟩
  calc
    LJMod36AtomicCert.Vlong ℓ ‖x‖ = V_long A B x := setIntegral_congr_set Ioo_ae_eq_Ioc.symm
    _ = _ := laplace_split_cosine_inversion A B x

/-- With Mathlib's total integral, a constant frequency density on the plane has zero
cosine integral at every frequency, although it is not integrable. -/
theorem cosine_identity_without_integrable :
    (∀ x : Point2, (0 : ℝ) = ∫ ξ : Point2, (1 : ℝ) * Real.cos (2 * Real.pi * inner ℝ x ξ)) ∧
    Summable (fun _ : Unit => ∫ _ξ : Point2, ‖(1 : ℝ)‖) ∧
    ¬ Integrable (fun _ : Point2 => (1 : ℝ)) := by
  refine ⟨?_, (hasSum_fintype _).summable, ?_⟩
  · intro x
    simp only [one_mul]
    by_cases hx : x = 0
    · simp [hx, measureReal_def]
    · symm
      apply integral_eq_zero_of_add_right_eq_neg (g := ((2 * ‖x‖ ^ 2)⁻¹ : ℝ) • x)
      intro ξ
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [show 2 * Real.pi * (inner ℝ x ξ + (2 * ‖x‖^2)⁻¹ * ‖x‖^2) =
        2 * Real.pi * inner ℝ x ξ + Real.pi by field_simp [norm_ne_zero_iff.mpr hx]]
      exact Real.cos_add_pi _
  · simp [integrable_const_iff, isFiniteMeasure_iff]

private theorem integrable_atomic_sum {ι : Type*} [Countable ι] {F : ι → Point2 → ℝ}
    (hi : ∀ i, Integrable (F i)) (hs : Summable fun i => ∫ ξ, ‖F i ξ‖) :
    Integrable (fun ξ => ∑' i, F i ξ) := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), ?_⟩
  change (∫⁻ ξ, ‖∑' i, F i ξ‖ₑ) < ⊤
  refine lt_of_le_of_lt (lintegral_mono (fun ξ => eNorm_tsum_le_tsum_eNorm (f := fun i => F i ξ))) ?_
  rw [lintegral_tsum (fun i => (hi i).1.eNorm)]
  have he (i : ι) : ∫⁻ ξ, ‖F i ξ‖ₑ = ‖∫ ξ, ‖F i ξ‖‖ₑ := by
    exact (eNorm_integral_norm_eq_lintegral_eNorm (hi i)).symm
  simp_rw [he]
  exact (tsum_eNorm_ne_top_iff_summable_norm.mpr hs.norm).lt_top

theorem atomic_series_cosine_inversion {ι : Type*} [Countable ι]
    (A B : ℝ) (g G : ι → Point2 → ℝ) (hi : ∀ i, Integrable (G i))
    (hs : Summable fun i => ∫ ξ, ‖G i ξ‖)
    (hp : ∀ i x, g i x = ∫ ξ, G i ξ * Real.cos (2 * Real.pi * inner ℝ x ξ)) :
    Integrable (fun ξ => W_short A B ξ + ∑' i, G i ξ) ∧
    ∀ x, V_long A B x + ∑' i, g i x =
      ∫ ξ, (W_short A B ξ + ∑' i, G i ξ) * Real.cos (2 * Real.pi * inner ℝ x ξ) := by
  have hG := integrable_atomic_sum hi hs
  refine ⟨(W_short_integrable A B).add hG, ?_⟩
  intro x
  let k := fun ξ => Real.cos (2 * Real.pi * inner ℝ x ξ)
  have hk (ξ) : ‖k ξ‖ ≤ 1 := Real.abs_cos_le_one _
  have hmul {f : Point2 → ℝ} (hf : Integrable f) : Integrable (fun ξ => f ξ * k ξ) := by
    exact hf.mul_bdd (c := 1) (show Continuous k by dsimp [k]; fun_prop).aestronglyMeasurable
      (Eventually.of_forall hk)
  have hsum : Summable (fun i => ∫ ξ, ‖G i ξ * k ξ‖) :=
    hs.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun i =>
      integral_mono (hmul (hi i)).norm (hi i).norm (fun ξ => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hk ξ))
  change V_long A B x + ∑' i, g i x = ∫ ξ, (W_short A B ξ + ∑' i, G i ξ) * k ξ
  simp_rw [add_mul]
  rw [integral_add (hmul (W_short_integrable A B)) (hmul hG), laplace_split_cosine_inversion]
  congr 1
  simp_rw [hp, ← tsum_mul_right]
  exact integral_tsum_of_summable_integral_norm (fun i => hmul (hi i)) hsum

/-! ## Epstein sums and finite triangular clusters -/

def a2Vec (m n : ℤ) : Point2 := WithLp.toLp 2 ![(m : ℝ) + n / 2, Real.sqrt 3 * n / 2]

theorem a2Vec_norm_sq (m n : ℤ) : ‖a2Vec m n‖ ^ 2 = (a2QuadForm m n : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [a2Vec, Fin.sum_univ_two, a2QuadForm]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    show (Real.sqrt 3 * n) ^ 2 = 3 * (n : ℝ) ^ 2 by rw [mul_pow, Real.sq_sqrt (by norm_num)]]

theorem a2QuadForm_ge_half_sum_sq (m n : ℤ) :
    ((m : ℝ) ^ 2 + (n : ℝ) ^ 2) / 2 ≤ (a2QuadForm m n : ℝ) := by
  push_cast [a2QuadForm]
  nlinarith [sq_nonneg ((m : ℝ) + n)]

abbrev A2Index := {p : ℤ × ℤ // p ≠ (0, 0)}

def Z_A2_6 : ℝ := ∑' p : A2Index, ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ 3

def Z_A2_12 : ℝ := ∑' p : A2Index, ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ 6

private theorem quad_pos (p : A2Index) : 0 < (a2QuadForm p.1.1 p.1.2 : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (a2QuadForm_nonneg _ _) (fun h =>
    p.2 (Prod.ext ((a2QuadForm_eq_zero_iff _ _).mp h.symm).1
      ((a2QuadForm_eq_zero_iff _ _).mp h.symm).2))

private theorem epstein_summable (s : ℕ) (hs : 1 < s) :
    Summable (fun p : A2Index => ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ s) := by
  let v (p : A2Index) : Fin 2 → ℤ := ![p.1.1, p.1.2]
  have hv : Function.Injective v := by
    intro p q h
    exact Subtype.ext (Prod.ext (congrFun h 0) (congrFun h 1))
  have hk : (2 : ℝ) < (2 * s : ℕ) := by exact_mod_cast (by omega : 2 < 2 * s)
  have H := ((EisensteinSeries.summable_one_div_norm_rpow hk).comp_injective hv).mul_left (2^s : ℝ)
  apply H.of_nonneg_of_le (fun p => pow_nonneg (inv_nonneg.mpr (quad_pos p).le) _)
  intro p
  have hm : ‖v p‖ ^ 2 ≤ (p.1.1 : ℝ)^2 + (p.1.2 : ℝ)^2 := by
    simp only [v, EisensteinSeries.norm_eq_max_natAbs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
    rcases le_total |(p.1.1 : ℝ)| |(p.1.2 : ℝ)| with h | h
    · rw [max_eq_right h, sq_abs]; linarith [sq_nonneg (p.1.1 : ℝ)]
    · rw [max_eq_left h, sq_abs]; linarith [sq_nonneg (p.1.2 : ℝ)]
  have hp : 0 < ‖v p‖ := norm_pos_iff.mpr fun h =>
    p.2 (Prod.ext (congrFun h 0) (congrFun h 1))
  change _ ≤ 2 ^ s * ‖v p‖ ^ (-((2 * s : ℕ) : ℝ))
  rw [Real.rpow_neg hp.le, Real.rpow_natCast, pow_mul, ← inv_pow, ← mul_pow]
  apply pow_le_pow_left₀ (inv_nonneg.mpr (quad_pos p).le)
  rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hp), inv_mul_eq_div,
    div_le_iff₀ (quad_pos p)]
  linarith [a2QuadForm_ge_half_sum_sq p.1.1 p.1.2]

theorem Z_A2_6_summable :
    Summable (fun p : A2Index => ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ 3) :=
  epstein_summable 3 (by decide)

theorem Z_A2_12_summable :
    Summable (fun p : A2Index => ((a2QuadForm p.1.1 p.1.2 : ℝ))⁻¹ ^ 6) :=
  epstein_summable 6 (by decide)

theorem Z_A2_6_pos : 0 < Z_A2_6 :=
  Z_A2_6_summable.tsum_pos (fun p => (pow_pos (inv_pos.mpr (quad_pos p)) _).le)
    ⟨(1, 0), by decide⟩ (by norm_num [a2QuadForm])

theorem Z_A2_12_pos : 0 < Z_A2_12 :=
  Z_A2_12_summable.tsum_pos (fun p => (pow_pos (inv_pos.mpr (quad_pos p)) _).le)
    ⟨(1, 0), by decide⟩ (by norm_num [a2QuadForm])

def a2Cluster (a : ℝ) (N : ℕ) (i : Fin N) : Point2 :=
  a • a2Vec (i.val.unpair.1 : ℤ) (i.val.unpair.2 : ℤ)

theorem a2Cluster_collisionFree {a : ℝ} (ha : 0 < a) (N : ℕ) :
    CollisionFree (a2Cluster a N) := by
  intro i j hij h
  have h' := (smul_right_injective _ ha.ne') h
  have h0 := congrArg (fun x : Point2 => x 0) h'
  have h1 := congrArg (fun x : Point2 => x 1) h'
  change (i.val.unpair.1 : ℝ) + i.val.unpair.2 / 2 = j.val.unpair.1 + j.val.unpair.2 / 2 at h0
  change Real.sqrt 3 * (i.val.unpair.2 : ℝ) / 2 = Real.sqrt 3 * j.val.unpair.2 / 2 at h1
  have hs : (i.val.unpair.2 : ℝ) = j.val.unpair.2 := by
    exact mul_left_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) (by linarith)
  rw [hs] at h0
  have hp : i.val.unpair = j.val.unpair := Prod.ext (by exact_mod_cast (add_right_cancel h0))
    (by exact_mod_cast hs)
  exact hij (Fin.ext (Nat.pairEquiv.symm.injective hp))

private abbrev Site := ℤ × ℤ

private def site (i : ℕ) : Site := (i.unpair.1, i.unpair.2)

private theorem site_inj : Function.Injective site := by
  intro i j h
  apply Nat.pairEquiv.symm.injective
  change i.unpair = j.unpair
  have h₁ : (i.unpair.1 : ℤ) = j.unpair.1 := congrArg Prod.fst h
  have h₂ : (i.unpair.2 : ℤ) = j.unpair.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private def patch (N : ℕ) : Finset Site := (Finset.range N).image site

private theorem card_patch (N : ℕ) : (patch N).card = N := by
  rw [patch, Finset.card_image_of_injective _ site_inj, Finset.card_range]

private def overlap (N : ℕ) (d : Site) : Finset Site := (patch N).filter (fun p => p+d ∈ patch N)

private theorem mem_patch {N : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxs : x < N.sqrt) (hys : y < N.sqrt) : (x,y) ∈ patch N := by
  refine Finset.mem_image.mpr ⟨Nat.pair x.toNat y.toNat, Finset.mem_range.mpr ?_, ?_⟩
  · apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
    apply le_trans _ (Nat.sqrt_le' N)
    apply Nat.pow_le_pow_left
    omega
  · simp [site, hx, hy]

private theorem overlap_lower (N : ℕ) (d : Site) :
    (N.sqrt - 2 * (d.1.natAbs + d.2.natAbs))^2 ≤ (overlap N d).card := by
  let m := d.1.natAbs + d.2.natAbs
  let k := N.sqrt - 2*m
  let interior := (Finset.range k) ×ˢ (Finset.range k)
  let shift (ij : ℕ × ℕ) : Site := ((ij.1 : ℤ) + (m : ℤ), (ij.2 : ℤ) + (m : ℤ))
  have hmap : ∀ ij ∈ interior, shift ij ∈ overlap N d := by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    simp only [Finset.mem_range, k] at hi hj
    have hdx := Int.le_natAbs (a := d.1)
    have hdy := Int.le_natAbs (a := d.2)
    have hlx := Lean.Omega.Int.neg_le_natAbs (a := d.1)
    have hly := Lean.Omega.Int.neg_le_natAbs (a := d.2)
    have hx : (d.1.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_add_right _ _
    have hy : (d.2.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    have hi' : (i : ℤ) + 2*(m : ℤ) < N.sqrt := by exact_mod_cast (show i + 2*m < N.sqrt by omega)
    have hj' : (j : ℤ) + 2*(m : ℤ) < N.sqrt := by exact_mod_cast (show j + 2*m < N.sqrt by omega)
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_patch (x := (i : ℤ) + m) (y := (j : ℤ) + m) <;> omega
    · apply mem_patch (x := (i : ℤ) + m + d.1) (y := (j : ℤ) + m + d.2) <;> omega
  have hi : Function.Injective shift := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    dsimp [shift] at ha hb
    exact Prod.ext (by omega) (by omega)
  simpa only [interior, Finset.card_product, Finset.card_range, sq, k, m] using
    Finset.card_le_card_of_injOn shift hmap hi.injOn

private def density (N : ℕ) (d : Site) : ℝ := ((overlap N d).card : ℝ) / N

private theorem density_le_one (N : ℕ) (d : Site) : density N d ≤ 1 := by
  by_cases h : N = 0
  · simp [density, h]
  · rw [density, div_le_one (by positivity)]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_patch N)

private theorem density_tendsto (d : Site) : Tendsto (density · d) atTop (𝓝 1) := by
  let m := 2 * (d.1.natAbs + d.2.natAbs)
  have hs : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr (fun k =>
    (eventually_ge_atTop (k^2)).mono (fun n h => Nat.le_sqrt'.mpr h))
  have hlast : Tendsto (fun n : ℕ => ((m : ℝ)+1) / (n.sqrt+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff.mpr hs).atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun n : ℕ => (1-((m:ℝ)+1)/(n.sqrt+1 : ℝ))^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.sub hlast).pow 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds _
    (Eventually.of_forall fun n => density_le_one n d)
  filter_upwards [hs.eventually_ge_atTop m, eventually_gt_atTop 0] with n hn hpos
  have hl : ((n.sqrt : ℝ)-m)^2 ≤ (overlap n d).card := by
    rw [← Nat.cast_sub hn]
    exact_mod_cast overlap_lower n d
  have hu : (n : ℝ) ≤ (n.sqrt+1 : ℝ)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' n).le
  rw [show 1 - ((m:ℝ)+1)/(n.sqrt+1 : ℝ) = ((n.sqrt:ℝ)-m)/(n.sqrt+1 : ℝ) by
    field_simp; ring, div_pow, density]
  exact div_le_div₀ (by positivity) hl (by positivity) hu

private def latticePair (a : ℝ) (p : Site) : ℝ := ljPotential ‖a • a2Vec p.1 p.2‖

private theorem latticePair_formula {a : ℝ} (ha : 0 < a) (p : Site) :
    latticePair a p = a⁻¹ ^ 12 * ((a2QuadForm p.1 p.2 : ℝ))⁻¹ ^ 6 -
      2 * a⁻¹ ^ 6 * ((a2QuadForm p.1 p.2 : ℝ))⁻¹ ^ 3 := by
  simp only [latticePair, ljPotential, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_inv_rev, mul_pow, ← a2Vec_norm_sq, ← inv_pow]
  ring

private theorem latticePair_hasSum {a : ℝ} (ha : 0 < a) :
    HasSum (latticePair a) (2 * e_lat Z_A2_6 Z_A2_12 a) := by
  have hs := (Z_A2_12_summable.hasSum.mul_left (a⁻¹^12)).sub
    (Z_A2_6_summable.hasSum.mul_left (2*a⁻¹^6))
  have hp : HasSum (fun p : A2Index => latticePair a p.1) (2*e_lat Z_A2_6 Z_A2_12 a) := by
    convert hs using 1
    · funext p
      exact latticePair_formula ha _
    · unfold Z_A2_6 Z_A2_12 e_lat
      ring
  change HasSum (latticePair a ∘ (Subtype.val : A2Index → Site)) _ at hp
  have hp' := (hasSum_subtype_iff_indicator (s := {p : Site | p ≠ (0,0)}) (f := latticePair a)).mp hp
  convert hp' using 1
  funext p
  by_cases h : p = (0,0)
  · simp [h, latticePair_formula ha, a2QuadForm]
  · simp [Set.indicator_of_mem, h]

private theorem patch_energy_sum {a : ℝ} (N : ℕ) :
    2 * ljEnergy (a2Cluster a N) =
      ∑ p ∈ patch N, ∑ q ∈ patch N, latticePair a (q-p) := by
  classical
  have hdiff (i j : Fin N) : a2Cluster a N j - a2Cluster a N i =
      a • a2Vec ((site j - site i).1) ((site j - site i).2) := by
    rw [a2Cluster, a2Cluster, ← smul_sub]
    congr 1
    ext k
    fin_cases k <;> simp [a2Vec, site] <;> ring
  have hpair (i j : Fin N) : ljPotential ‖a2Cluster a N i - a2Cluster a N j‖ =
      latticePair a (site j-site i) := by rw [norm_sub_rev, hdiff]; rfl
  rw [ljEnergy_eq_half_offDiag_sum, ← mul_assoc]
  norm_num
  simp_rw [hpair]
  have hv0 : a2Vec 0 0 = 0 := by ext k; fin_cases k <;> simp [a2Vec]
  have hz : latticePair a 0 = 0 := by simp [latticePair, hv0, ljPotential]
  simp only [Finset.sum_filter]
  have he (i j : Fin N) : (if ¬ j = i then latticePair a (site j-site i) else 0) =
      latticePair a (site j-site i) := by by_cases h : j = i <;> simp [h, hz]
  simp_rw [he]
  simp only [patch, Finset.sum_image site_inj.injOn, ← Fin.sum_univ_eq_sum_range]

private theorem translated_row (s : Finset Site) (p : Site) (F : Site → ℝ) :
    ∑ q ∈ s, F (q-p) = ∑' d : Site, if p+d ∈ s then F d else 0 := by
  classical
  let t := s.image (fun q => q-p)
  have ht (d : Site) : d ∈ t ↔ p+d ∈ s := by
    simp only [t, Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [add_comm p] using hq
    · intro h
      exact ⟨p+d,h,by abel⟩
  rw [tsum_eq_sum (s := t) (fun d hd => ite_eq_right (fun h => hd ((ht d).mpr h)))]
  rw [Finset.sum_congr rfl (fun d hd => ite_eq_left ((ht d).mp hd)), Finset.sum_image]
  intro x _ y _ h
  exact sub_left_injective h

private theorem patch_energy_density {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ljEnergy (a2Cluster a N) / N = (1/2 : ℝ) *
      ∑' d : Site, density N d * latticePair a d := by
  classical
  let S := patch N
  let F := latticePair a
  have hs (p : Site) : Summable (fun d : Site => if p+d ∈ S then F d else 0) := by
    apply ((latticePair_hasSum ha).summable.indicator {d | p+d ∈ S}).congr
    intro d
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, F]
  have hcount (d : Site) : (∑ p ∈ S, if p+d ∈ S then F d else 0) = (overlap N d).card * F d := by
    rw [← Finset.sum_filter]
    simp [S, overlap]
  have h := patch_energy_sum (a := a) N
  change 2 * _ = ∑ p ∈ S, ∑ q ∈ S, F (q-p) at h
  simp_rw [translated_row] at h
  rw [← Summable.tsum_finsetSum (fun p _ => hs p)] at h
  simp_rw [hcount] at h
  have he (d : Site) : density N d * F d = ((overlap N d).card * F d) / N := by
    unfold density; ring
  change _ = _ * ∑' d, density N d * F d
  simp_rw [he, tsum_div_const]
  rw [← h]
  ring

theorem a2Cluster_energy_tendsto_at_spacing {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℕ => ljEnergy (a2Cluster a N) / N) atTop (𝓝 (e_lat Z_A2_6 Z_A2_12 a)) := by
  have h := latticePair_hasSum ha
  have hlim := tendsto_tsum_of_dominated_convergence h.summable.norm
    (f := fun N d => density N d * latticePair a d)
    (g := latticePair a)
    (fun d => by simpa using (density_tendsto d).mul_const (latticePair a d))
    (Eventually.of_forall fun N d => by
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ density N d by unfold density; positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (density_le_one N d))
  have hc := hlim.const_mul (1/2 : ℝ)
  simp only [h.tsum_eq, ← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul] at hc
  simpa only [patch_energy_density ha, one_div] using hc

theorem a2Cluster_energy_tendsto :
    Tendsto (fun N : ℕ => ljEnergy (a2Cluster (a_star Z_A2_6 Z_A2_12) N) / N)
      atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) := by
  rw [← (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).2.1]
  exact a2Cluster_energy_tendsto_at_spacing (Real.rpow_pos_of_pos (div_pos Z_A2_12_pos Z_A2_6_pos) _)

open LJMod36AtomicCert in
theorem lj2d_zero_gap_crystallization_master
    (ℓ : ℝ) (hℓ : 0 < ℓ) (f fhat : Point2 → ℝ) (hint : Integrable fhat)
    (hinv : ∀ u, f u = ∫ ξ, fhat ξ * Real.cos (2 * Real.pi * inner ℝ u ξ))
    (E_lat R_dual JR JH : ℝ → ℝ)
    (hE : HasDerivAt E_lat 0 1) (he : E_lat 1 = e_tri Z_A2_6 Z_A2_12)
    (hPoisson : ∀ l > 0, f 0 + 2 * E_lat l = l⁻¹ ^ 2 * fhat 0 + R_dual l)
    (hz : R_dual 1 = 0) (hd : HasDerivAt R_dual 0 1)
    (realSlack : ∀ u ≠ 0, JR (shellParameter u) =
      shellWeight (shellParameter u) * (ljPotential (ℓ * ‖u‖) - f u))
    (dualSlack : ∀ u, JH (shellParameter u) = shellWeight (shellParameter u) * fhat u)
    (Hreal : AtomicBarriers JR 0) (Hdual : AtomicBarriers JH (1/25))
    (originSplit : JH 0 = Hdual.finitePart 0 + Hdual.correction 0)
    (originCurv : CurvatureBound Hdual.correction (Icc 0 1) (tail_curv_err 0))
    (originJet : deriv Hdual.correction 1 = 0)
    (originSlope : ∀ s ∈ Icc 0 (1/25 : ℝ),
      HasDerivAt Hdual.finitePart (deriv Hdual.finitePart s) s ∧ 44 ≤ deriv Hdual.finitePart s)
    :
    (∀ N ≥ 1, ∀ X : Fin N → Point2, CollisionFree X → e_tri Z_A2_6 Z_A2_12 ≤ ljEnergy X / N) ∧
    Tendsto E_min atTop (𝓝 (e_tri Z_A2_6 Z_A2_12)) := by
  let X := a2Cluster (a_star Z_A2_6 Z_A2_12)
  let e := e_tri Z_A2_6 Z_A2_12
  apply LJMod36AtomicCert.lj2d_zero_gap_crystallization_master _ _ ℓ hℓ f fhat hint hinv
    E_lat R_dual JR JH hE he hPoisson hz hd realSlack dualSlack Hreal Hdual
    originSplit originCurv originJet originSlope (fun N => ljEnergy (X N) / N - e)
  · simpa only [X, e, sub_self] using a2Cluster_energy_tendsto.sub (tendsto_const_nhds (x := e))
  · intro N _
    refine ⟨X N, a2Cluster_collisionFree (Real.rpow_pos_of_pos (div_pos Z_A2_12_pos Z_A2_6_pos) _) N, ?_⟩
    change _ ≤ e + (_ - e)
    linarith

theorem e_tri_lt_neg_thirteen_fourths : e_tri Z_A2_6 Z_A2_12 < -(13/4 : ℝ) := by
  classical
  let s : Finset ℤ := {-2,-1,0,1,2}
  let S := s ×ˢ s
  have hpos (p : Site) : 0 ≤ -latticePair 1 p := by
    rw [latticePair_formula zero_lt_one]
    by_cases hp : p = (0,0)
    · norm_num [hp,a2QuadForm]
    have hq : 1 ≤ (a2QuadForm p.1 p.2 : ℝ) := by
      exact_mod_cast (show 1 ≤ a2QuadForm p.1 p.2 by
        have h : 0 < a2QuadForm p.1 p.2 := by exact_mod_cast quad_pos ⟨p,hp⟩
        omega)
    let t := ((a2QuadForm p.1 p.2 : ℝ))⁻¹
    have ht : 0 ≤ t := inv_nonneg.mpr (by linarith)
    have ht3 : t^3 ≤ 1 := pow_le_one₀ ht (inv_le_one_of_one_le₀ hq)
    norm_num only [inv_one, one_pow, one_mul, mul_one]
    change 0 ≤ -(t^6-2*t^3)
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht3), pow_nonneg ht 3]
  have h := (latticePair_hasSum zero_lt_one).neg.summable.sum_le_tsum S (fun p _ => hpos p)
  have hs : (13/2 : ℝ) < ∑ p ∈ S, -latticePair 1 p := by
    norm_num [S, s, Finset.sum_product, latticePair_formula zero_lt_one, a2QuadForm]
  simp only [tsum_neg, (latticePair_hasSum zero_lt_one).tsum_eq] at h
  have hopt := (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).1 1 zero_lt_one
  linarith

/-! ## Local geometry and periodic uniqueness -/

theorem a2_pair_potential_strictly_neg {a : ℝ} (ha : 891 / 1000 ≤ a)
    {q : ℕ} (hq : 1 ≤ q) : ljPotential (a * Real.sqrt q) < 0 := by
  have hs : 1 ≤ Real.sqrt q := (Real.one_le_sqrt).mpr (by exact_mod_cast hq)
  let r := a * Real.sqrt q
  have hr : 891 / 1000 ≤ r := by
    change _ ≤ a * Real.sqrt q
    calc 891 / 1000 = 891 / 1000 * 1 := by ring
         _ ≤ _ := mul_le_mul ha hs (by norm_num) (by linarith)
  have hr0 : 0 < r := by linarith
  have h6 : 1 < 2 * r^6 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (891 / 1000 : ℝ)) hr 6
    norm_num at h
    linarith
  change r⁻¹ ^ 12 - 2 * r⁻¹ ^ 6 < 0
  rw [show r⁻¹ ^ 12 = r⁻¹ ^ 6 * r⁻¹ ^ 6 by ring, ← sub_mul]
  apply mul_neg_of_neg_of_pos _ (pow_pos (inv_pos.mpr hr0) _)
  rw [sub_neg, inv_pow, inv_lt_comm₀ (pow_pos hr0 _) (by norm_num)]
  linarith

private theorem unit_triangle_integer_coords (u v w : Point2)
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1) (huv : ‖u - v‖ ^ 2 = 1)
    (k l r : ℤ) (hk : ‖w‖ ^ 2 = (k : ℝ)) (hl : ‖w - u‖ ^ 2 = (l : ℝ))
    (hr : ‖w - v‖ ^ 2 = (r : ℝ)) :
    ∃ m n : ℤ, w = (m : ℝ) • u + (n : ℝ) • v := by
  rw [norm_sub_sq_real, hu, hv] at huv
  have huv' : inner ℝ u v = 1 / 2 := by linarith
  have hvu : inner ℝ v u = 1 / 2 := (real_inner_comm u v).trans huv'
  have huu := (real_inner_self_eq_norm_sq u).trans hu
  have hvv := (real_inner_self_eq_norm_sq v).trans hv
  have hind : LinearIndependent ℝ ![u, v] := by
    apply LinearIndependent.pair_iffₛ.mpr
    intro s t s' t' h
    have h₁ := congrArg (inner ℝ u) h
    have h₂ := congrArg (inner ℝ v) h
    simp only [inner_add_right, real_inner_smul_right, huu, hvv, huv', hvu] at h₁ h₂
    constructor <;> linarith
  have hspan : Submodule.span ℝ ({u, v} : Set Point2) = ⊤ := by
    simpa only [Matrix.range_cons_cons_empty] using
      hind.span_eq_top_of_card_eq_finrank (by simp [Point2])
  obtain ⟨s, t, hw⟩ := Submodule.mem_span_pair.mp (show w ∈ Submodule.span ℝ {u, v}
    by rw [hspan]; trivial)
  have hQ (b c : ℝ) : ‖b • u + c • v‖ ^ 2 = b ^ 2 + b*c + c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, huv', hvu]
    ring
  have hwu : w - u = (s-1) • u + t • v := by rw [← hw]; module
  have hwv : w - v = s • u + (t-1) • v := by rw [← hw]; module
  rw [← hw, hQ] at hk
  rw [hwu, hQ] at hl
  rw [hwv, hQ] at hr
  let A : ℤ := k + 1 - l
  let B : ℤ := k + 1 - r
  have hA : (A : ℝ) = 2*s + t := by dsimp [A]; push_cast; linarith
  have hB : (B : ℝ) = s + 2*t := by dsimp [B]; push_cast; linarith
  have hnorm : A^2 - A*B + B^2 = 3*k := by
    exact_mod_cast (show (A : ℝ)^2 - A*B + B^2 = 3*k by rw [hA, hB, ← hk]; ring)
  have hdiv : 3 ∣ (A+B)^2 := ⟨k + A*B, by linear_combination hnorm⟩
  have hsum := (show Prime (3 : ℤ) by norm_num).dvd_of_dvd_pow hdiv
  obtain ⟨d, hd⟩ := hsum
  refine ⟨A - d, B - d, ?_⟩
  have hdr : (A : ℝ) + B = 3 * d := by exact_mod_cast hd
  have hm : ((A-d : ℤ) : ℝ) = s := by push_cast; linarith
  have hn : ((B-d : ℤ) : ℝ) = t := by push_cast; linarith
  rwa [hm, hn, eq_comm]

theorem equilateral_triangle_forces_a2_sublattice {a : ℝ} (ha : 0 < a) (P : Set Point2)
    (hP : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ q : ℕ, 0 < q ∧ ‖x-y‖^2 = (q : ℝ)*a^2)
    {p0 p1 p2 : Point2} (h0 : p0 ∈ P) (h1 : p1 ∈ P) (h2 : p2 ∈ P)
    (h10 : ‖p1-p0‖ = a) (h20 : ‖p2-p0‖ = a) (h12 : ‖p1-p2‖ = a) :
    ∀ z ∈ P, ∃ m n : ℤ, z = p0 + (m : ℝ) • (p1-p0) + (n : ℝ) • (p2-p0) := by
  intro z hz
  let f (y : Point2) := a⁻¹ • (y - p0)
  have hsub (x y : Point2) : f x - f y = a⁻¹ • (x-y) := by
    simp [f, ← smul_sub]
  have hnorm (v : Point2) : ‖a⁻¹ • v‖ ^ 2 = (a^2)⁻¹ * ‖v‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow]
  have hq (y : Point2) (hy : y ∈ P) : ∃ k : ℤ, ‖a⁻¹ • (z-y)‖^2 = (k : ℝ) := by
    by_cases h : z = y
    · exact ⟨0, by simp [h]⟩
    obtain ⟨k, _, hk⟩ := hP z hz y hy h
    exact ⟨k, by rw [hnorm, hk]; push_cast; field_simp [ha.ne']⟩
  obtain ⟨k, hk⟩ := hq p0 h0
  obtain ⟨l, hl⟩ := hq p1 h1
  obtain ⟨r, hr⟩ := hq p2 h2
  obtain ⟨m, n, hmn⟩ := unit_triangle_integer_coords (f p1) (f p2) (f z)
    (by simp [f, hnorm, h10, ha.ne']) (by simp [f, hnorm, h20, ha.ne'])
    (by simp [hsub, hnorm, h12, ha.ne']) k l r hk (hsub _ _ ▸ hl) (hsub _ _ ▸ hr)
  refine ⟨m, n, ?_⟩
  have h := congrArg (a • ·) hmn
  simp only [f, smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul] at h
  rw [show a * (m * a⁻¹) = (m : ℝ) by field_simp,
      show a * (n * a⁻¹) = (n : ℝ) by field_simp] at h
  linear_combination (norm := module) h

theorem four_neighbors_force_equilateral_triangle {a : ℝ} (ha : 0 < a)
    (x0 : Point2) (y : Fin 4 → Point2) (hy : ∀ i, ‖y i - x0‖ = a)
    (hd : ∀ i j, i ≠ j → ∃ q : ℕ, 1 ≤ q ∧ q ≠ 2 ∧ ‖y i-y j‖^2 = (q : ℝ)*a^2) :
    ∃ i j, i ≠ j ∧ ‖y i-y j‖ = a := by
  by_contra! h
  let v i := y i - x0
  have hf (i j : Fin 4) (hij : i ≠ j) : 2 * inner ℝ (v i) (v j) ≤ -(a^2) := by
    obtain ⟨q, hq, htwo, heq⟩ := hd i j hij
    have hone : q ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, one_mul] at heq
      exact h i j hij ((pow_left_inj₀ (norm_nonneg _) ha.le (by decide : 2 ≠ 0)).mp heq)
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    have hs : v i - v j = y i - y j := by simp [v]
    rw [← hs, norm_sub_sq_real, show ‖v i‖ = a from hy i, show ‖v j‖ = a from hy j] at heq
    linarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg a)]
  have hp := sq_nonneg ‖v 0 + v 1 + v 2 + v 3‖
  simp only [norm_add_sq_real, inner_add_left, show ∀ i, ‖v i‖ = a from hy] at hp
  linarith [hf 0 1 (by decide), hf 0 2 (by decide), hf 0 3 (by decide),
    hf 1 2 (by decide), hf 1 3 (by decide), hf 2 3 (by decide), sq_pos_of_pos ha]

/-- The circle average of the inverse sixth power of the distance dominates its center
value on every disk which misses the pole. -/
theorem circle_average_inverse_sixth (c : ℂ) {R : ℝ} (hR : |R| < ‖c‖) :
    ‖c‖⁻¹ ^ 6 ≤ Real.circleAverage (fun w : ℂ => ‖w‖⁻¹ ^ 6) c R := by
  let f := fun w : ℂ => w⁻¹ ^ 6
  have hn (w : ℂ) (hw : w ∈ Metric.closedBall c |R|) : w ≠ 0 := by
    rintro rfl
    exact (not_le.mpr hR) (by simpa [Metric.mem_closedBall] using hw)
  have hd : DiffContOnCl ℂ f (Metric.ball c |R|) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (((differentiableAt_id.inv (hn w (Metric.closure_ball_subset_closedBall hw))).pow 6).differentiableWithinAt)
  have hval : Real.circleAverage f c R = f c := hd.circleAverage
  calc
    ‖c‖⁻¹ ^ 6 = ‖Real.circleAverage f c R‖ := by rw [hval]; simp [f]
    _ ≤ _ := by
      unfold Real.circleAverage
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
      simpa [f] using intervalIntegral.norm_integral_le_integral_norm
        (a := (0 : ℝ)) (b := 2 * Real.pi) Real.two_pi_pos.le (f := fun θ => f (circleMap c R θ))

theorem local_energy_bound_strict {a : ℝ} (ha : 98/100 ≤ a) :
    -(13/2 : ℝ) < -3 - 4 / (a^6 * (Real.sqrt 3 - 1/2)^4) := by
  have hs : (17/10 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : 0 ≤ (98/100 : ℝ)) ha 6)
    (pow_le_pow_left₀ (by norm_num : 0 ≤ (6/5 : ℝ)) (show (6/5 : ℝ) ≤ Real.sqrt 3-1/2 by linarith) 4)
    (by norm_num) (pow_nonneg (by linarith) _)
  norm_num at h
  have hp : 0 < a^6 * (Real.sqrt 3-1/2)^4 := by linarith
  have : 4 / (a^6 * (Real.sqrt 3-1/2)^4) < 7/2 := (div_lt_iff₀ hp).mpr (by linarith)
  linarith

private theorem disk_area (x : Point2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r^2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal, hr, Real.pi_pos.le]

private theorem annulus_count {ι : Type*} (s : Finset ι) (Y : ι → Point2) {b t : ℝ}
    (hb : 1/2 ≤ b) (ht : b ≤ t)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (Y i) (Y j))
    (hmin : ∀ i ∈ s, b ≤ ‖Y i‖) (hmax : ∀ i ∈ s, ‖Y i‖ ≤ t) :
    (s.card : ℝ) ≤ 4*((t+1/2)^2-(b-1/2)^2) := by
  let U := ⋃ i ∈ s, Metric.ball (Y i) (1/2 : ℝ)
  have hballs : (s : Set ι).PairwiseDisjoint (fun i => Metric.ball (Y i) (1/2 : ℝ)) := by
    intro i hi j hj hij
    apply Metric.ball_disjoint_ball
    linarith [hsep i hi j hj hij]
  have harea : volume.real U = s.card * ((1/2 : ℝ)^2 * Real.pi) := by
    rw [show volume.real U = _ from measureReal_biUnion_finset hballs
      (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_ne_top)]
    simp only [disk_area _ (by norm_num : (0:ℝ) ≤ 1/2), Finset.sum_const, nsmul_eq_mul]
  have hdisj : Disjoint U (Metric.ball (0 : Point2) (b-1/2)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx0
    obtain ⟨i,hi, hxi⟩ := Set.mem_iUnion₂.mp hx
    have h := dist_triangle (Y i) x 0
    rw [dist_zero_right, dist_zero_right, dist_comm (Y i)] at h
    rw [Metric.mem_ball, dist_zero_right] at hx0
    exact (not_lt_of_ge (hmin i hi)) (by linarith [Metric.mem_ball.mp hxi])
  have hsub : U ∪ Metric.ball 0 (b-1/2) ⊆ Metric.ball (0:Point2) (t+1/2) := by
    rintro x (hx|hx)
    · obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp hx
      apply Metric.mem_ball.mpr
      apply (dist_triangle x (Y i) 0).trans_lt
      rw [dist_zero_right]
      linarith [hmax i hi, Metric.mem_ball.mp hxi]
    · exact Metric.ball_subset_ball (by linarith) hx
  have hU : volume U ≠ ⊤ := (measure_mono (Set.Subset.trans Set.subset_union_left hsub)).trans_lt
    (measure_ball_lt_top (μ := volume)) |>.ne
  have h := measureReal_mono (μ := volume) hsub
  rw [measureReal_union hdisj measurableSet_ball hU measure_ball_ne_top, harea,
    disk_area _ (by linarith : 0 ≤ b-1/2), disk_area _ (by linarith : 0 ≤ t+1/2)] at h
  apply (mul_le_mul_iff_of_pos_right Real.pi_pos).mp
  linarith only [h]

private def invMoment (n : ℕ) (t : ℝ) : ℝ := t⁻¹ ^ n

private theorem moment_tail {c : ℝ} (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    IntegrableOn (invMoment (n+1)) (Ioi c) ∧
    ∫ t in Ioi c, invMoment (n+1) t = c⁻¹ ^ n / n := by
  let s : ℝ := -((n+1 : ℕ) : ℝ)
  have hs : s < -1 := by dsimp [s]; push_cast; linarith [Nat.cast_pos (α := ℝ).mpr hn]
  have he (t : ℝ) (ht : t ∈ Ioi c) : invMoment (n+1) t = t ^ s := by
    dsimp only [s]
    rw [Real.rpow_neg (hc.trans ht).le, Real.rpow_natCast, invMoment, inv_pow]
  refine ⟨(integrableOn_Ioi_rpow_of_lt hs hc).congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt hs hc]
  have he' : s + 1 = -(n:ℝ) := by dsimp [s]; push_cast; ring
  rw [he', Real.rpow_neg hc.le, Real.rpow_natCast, inv_pow]
  ring

private theorem separated_tail_sum_bound {ι : Type*} (s : Finset ι) (Y : ι → Point2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ dist (Y i) (Y j))
    (hmin : ∀ i ∈ s, Real.sqrt 3 ≤ ‖Y i‖) :
    ∑ i ∈ s, 2 * ‖Y i‖⁻¹ ^ 6 ≤ 4 / (Real.sqrt 3 - 1/2)^4 := by
  classical
  let b := (173/100 : ℝ)
  have hb : b ≤ Real.sqrt 3 := by
    dsimp [b]; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  let H (i : ι) := (Ioi ‖Y i‖).indicator (fun t => 12 * invMoment 7 t)
  have hJ (i) (hi : i ∈ s) : IntegrableOn (H i) (Ioi b) ∧
      ∫ t in Ioi b, H i t = 2 * ‖Y i‖⁻¹ ^ 6 := by
    have hb' := hb.trans (hmin i hi)
    have hr : 0 < ‖Y i‖ := (by norm_num [b] : 0 < b).trans_le hb'
    have hm := moment_tail hr 6 (by decide)
    have hsub := Set.Ioi_subset_Ioi hb'
    constructor
    · apply (integrable_indicator_iff measurableSet_Ioi).mpr
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
      exact hm.1.const_mul 12
    · dsimp only [H]
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr hsub, integral_const_mul, hm.2]
      ring
  let C := 48 * (1/4 - (b-1/2)^2)
  let B := fun t => 48*invMoment 5 t + 48*invMoment 6 t + C*invMoment 7 t
  have hb0 : 0 < b := by norm_num [b]
  have h5 := moment_tail hb0 4 (by decide)
  have h6 := moment_tail hb0 5 (by decide)
  have h7 := moment_tail hb0 6 (by decide)
  have hB : IntegrableOn B (Ioi b) := ((h5.1.const_mul 48).add (h6.1.const_mul 48)).add (h7.1.const_mul C)
  have hle : ∀ t ∈ Ioi b, ∑ i ∈ s, H i t ≤ B t := by
    intro t ht
    let u := s.filter (fun i => ‖Y i‖ < t)
    have hc := annulus_count u Y (b := b) (by norm_num [b]) ht.le
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => hb.trans (hmin i (Finset.mem_filter.mp hi).1))
      (fun i hi => (Finset.mem_filter.mp hi).2.le)
    have ht0 := hb0.trans ht
    have hsum : ∑ i ∈ s, H i t = (u.card:ℝ)*(12*invMoment 7 t) := by
      simp only [H, Set.indicator_apply, Set.mem_Ioi, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, u]
    rw [hsum]
    apply (mul_le_mul_of_nonneg_right hc (show 0 ≤ 12 * invMoment 7 t by unfold invMoment; positivity)).trans_eq
    dsimp [B, C, invMoment]
    field_simp [ht0.ne']
    ring
  have h := setIntegral_mono_on (integrable_finsetSum _ (fun i hi => (hJ i hi).1)) hB measurableSet_Ioi hle
  rw [integral_finsetSum _ (fun i hi => (hJ i hi).1),
    Finset.sum_congr rfl (fun i hi => (hJ i hi).2)] at h
  apply h.trans
  dsimp only [B]
  have h56 : IntegrableOn (fun t => 48*invMoment 5 t + 48*invMoment 6 t) (Ioi b) :=
    (h5.1.const_mul 48).add (h6.1.const_mul 48)
  rw [integral_add h56 (h7.1.const_mul C),
    integral_add (h5.1.const_mul 48) (h6.1.const_mul 48)]
  simp only [integral_const_mul, h5.2, h6.2, h7.2]
  have hu : Real.sqrt 3 ≤ 174/100 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hd : (Real.sqrt 3 - 1/2)^4 ≤ ((174/100:ℝ)-1/2)^4 :=
    pow_le_pow_left₀ (by dsimp [b] at hb; linarith) (by linarith) _
  rw [le_div_iff₀ (pow_pos (by dsimp [b] at hb; linarith : 0 < Real.sqrt 3-1/2) _)]
  norm_num [C, b] at hd ⊢
  linarith

def localEnergy (P : Set Point2) (x : Point2) : ℝ :=
  ∑' y : P, ljPotential ‖y.1-x‖

theorem localEnergy_eq_off_diagonal (P : Set Point2) (x : Point2) :
    localEnergy P x = ∑' y : (P \ {x} : Set Point2), ljPotential ‖y.1-x‖ :=
  tsum_eq_tsum_sdiff_singleton (f := fun y : Point2 => ljPotential ‖y-x‖) P (b := x) (by simp [ljPotential])

/-- The disk packing estimate applies to the full infinite configuration by absolute convergence. -/
theorem no_equilateral_local_energy_lower_bound {a : ℝ} (ha : 98/100 ≤ a) (P : Set Point2)
    (x : Point2) (hx : x ∈ P)
    (hsep : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → a ≤ ‖y-z‖)
    (hnear : ∀ s : Finset Point2, (∀ y ∈ s, y ∈ P ∧ ‖y-x‖ = a) → s.card ≤ 3)
    (hgap : ∀ y ∈ P, y ≠ x → ‖y-x‖ ≠ a → Real.sqrt 3*a ≤ ‖y-x‖) :
    Summable (fun y : P => ljPotential ‖y.1-x‖) ∧
    -3 - 4/(a^6*(Real.sqrt 3-1/2)^4) ≤ localEnergy P x ∧
    -(13/2 : ℝ) < -3 - 4/(a^6*(Real.sqrt 3-1/2)^4) := by
  classical
  let f (p : P) := -ljPotential ‖p.1-x‖
  have ha0 : 0 < a := by linarith
  have hpos (p : P) : 0 ≤ f p := by
    by_cases he : p.1 = x
    · simp [f, he, ljPotential]
    have hr := hsep p.1 p.2 x hx he
    have ht := a2_pair_potential_strictly_neg (a := ‖p.1-x‖) (by linarith) (q := 1) (by decide)
    simpa [f] using ht.le
  let Y (p : P) := a⁻¹ • (p.1-x)
  have hY (p : P) : ‖Y p‖ = ‖p.1-x‖ / a := by
    simp [Y, norm_smul, abs_of_pos ha0, div_eq_inv_mul]
  have hf s : ∑ p ∈ s, f p ≤ 3 + 4/(a^6*(Real.sqrt 3-1/2)^4) := by
    let near := s.filter (fun p : P => ‖p.1-x‖ = a)
    let far := s.filter (fun p : P => p.1 ≠ x ∧ ‖p.1-x‖ ≠ a)
    have hn : (near.card : ℝ) ≤ 3 := by
      have h := hnear (near.image Subtype.val) (by
        intro y hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
      exact_mod_cast h
    have ht := separated_tail_sum_bound far Y (by
      intro i hi j hj hij
      have h := hsep _ i.2 _ j.2 (Subtype.val_injective.ne hij)
      rw [dist_eq_norm, show Y i-Y j = a⁻¹ • (i.val-j.val) by simp [Y, ← smul_sub],
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0), ← div_eq_inv_mul]
      exact (one_le_div ha0).mpr h) (by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        rw [hY, le_div_iff₀ ha0]
        exact hgap i.1 i.2 h.1 h.2)
    have hpoint (p : P) : f p ≤ (if ‖p.1-x‖ = a then 1 else 0) +
        (if p.1 ≠ x ∧ ‖p.1-x‖ ≠ a then (2 * ‖Y p‖⁻¹^6)/a^6 else 0) := by
      by_cases he : p.1 = x
      · simp [f, he, ha0.ne, ljPotential]
      by_cases hn : ‖p.1-x‖ = a
      · simp [hn, f]; linarith [ljPotential_ge_neg_one a]
      · simp only [hn, he, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add,
          hY, inv_div, div_pow, f, ljPotential]
        have hcancel : 2 * (a ^ 6 / ‖p.1-x‖^6) / a^6 = 2 * ‖p.1-x‖⁻¹^6 := by
          rw [inv_pow]; field_simp [ha0.ne', norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)]
        rw [hcancel]
        linarith [show 0 ≤ ‖p.1-x‖⁻¹^12 by positivity]
    calc
      _ ≤ _ := Finset.sum_le_sum (fun p _ => hpoint p)
      _ = near.card + (∑ p ∈ far, 2*‖Y p‖⁻¹^6)/a^6 := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_filter, near, far,
          Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_div]
      _ ≤ _ := by
        rw [show 4/(a^6*(Real.sqrt 3-1/2)^4) = (4/(Real.sqrt 3-1/2)^4)/a^6 by rw [div_div, mul_comm (a^6)]]
        exact add_le_add hn (div_le_div_of_nonneg_right ht (pow_nonneg ha0.le _))
  have hs := summable_of_sum_le hpos hf
  have ht := hs.tsum_le_of_sum_le hf
  simp only [f, tsum_neg] at ht
  refine ⟨by simpa [f] using hs.neg, ?_, local_energy_bound_strict ha⟩
  unfold localEnergy
  linarith

def a2Grid (p0 v1 v2 : Point2) : Set Point2 :=
  {z | ∃ m n : ℤ, z = p0 + (m:ℝ) • v1 + (n:ℝ) • v2}

def a2Set (a : ℝ) : Set Point2 := range (fun p : ℤ × ℤ => a • a2Vec p.1 p.2)

private theorem frame_isometry {a : ℝ} (ha : 0 < a) (o u v : Point2)
    (hu : ‖u‖ = a) (hv : ‖v‖ = a) (huv : ‖u-v‖ = a) :
    ∃ T : Point2 → Point2, Isometry T ∧ a2Grid o u v = T '' a2Set a := by
  let U := a⁻¹ • u
  let V := a⁻¹ • v
  have nU : ‖U‖ = 1 := by simp [U, norm_smul, abs_of_pos ha, hu, ha.ne']
  have nV : ‖V‖ = 1 := by simp [V, norm_smul, abs_of_pos ha, hv, ha.ne']
  have nUV : ‖U-V‖ = 1 := by simp [U,V,← smul_sub, norm_smul, abs_of_pos ha, huv, ha.ne']
  have hinner := norm_sub_sq_real U V
  rw [nU,nV,nUV] at hinner
  have hI : inner ℝ U V = 1/2 := by linarith
  let coeff (x : Point2) := x 1 / Real.sqrt 3
  let L (x : Point2) := (x 0 - coeff x) • U + (2*coeff x) • V
  let T (x : Point2) := o + L x
  have hQ (b c : ℝ) : ‖b • U + c • V‖^2 = b^2+b*c+c^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      (real_inner_self_eq_norm_sq U).trans (congrArg (·^2) nU),
      (real_inner_self_eq_norm_sq V).trans (congrArg (·^2) nV), hI, (real_inner_comm U V).trans hI]
    ring
  have hn (x : Point2) : ‖L x‖ = ‖x‖ := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    dsimp only [L]
    rw [hQ,EuclideanSpace.norm_sq_eq]
    simp [coeff, Fin.sum_univ_two]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      show (x 1)^2 * Real.sqrt 3^2 = (x 1)^2*3 by rw [Real.sq_sqrt (by norm_num)],
      show (x 0)^2 * Real.sqrt 3^2 = (x 0)^2*3 by rw [Real.sq_sqrt (by norm_num)]]
  have hT : Isometry T := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub]
    rw [← hn (x-y)]
    congr 1
    dsimp [L,coeff]
    simp only [sub_div, sub_smul, mul_sub]
    module
  have hsite (m n : ℤ) : T (a • a2Vec m n) = o + (m:ℝ) • u + (n:ℝ) • v := by
    have hcoeff : coeff (a • a2Vec m n) = a*n/2 := by
      change (a * (Real.sqrt 3 * n / 2)) / Real.sqrt 3 = _
      field_simp [show Real.sqrt 3 ≠ 0 by positivity]
    dsimp only [T,L]
    rw [hcoeff]
    change o + ((a * ((m:ℝ)+n/2)-a*n/2) • U + (2*(a*n/2)) • V) = _
    simp only [U,V,smul_smul]
    rw [show (a * ((m:ℝ)+n/2)-a*n/2)*a⁻¹ = m by field_simp [ha.ne']; ring,
        show (2*(a*n/2))*a⁻¹ = n by field_simp [ha.ne']]
    abel
  refine ⟨T,hT,?_⟩
  ext z
  constructor
  · rintro ⟨m,n,rfl⟩
    exact ⟨a • a2Vec m n, ⟨(m,n),rfl⟩, hsite m n⟩
  · rintro ⟨_,⟨⟨m,n⟩,rfl⟩,rfl⟩
    exact ⟨m,n,hsite m n⟩

private theorem local_grid_comparison {a : ℝ} (ha : 891/1000 ≤ a) {P : Set Point2}
    {T : Point2 → Point2} (hT : Isometry T) (hP : P ⊆ T '' a2Set a) {x : Point2} (hx : x ∈ P) :
    (P = T '' a2Set a → localEnergy P x = 2*e_lat Z_A2_6 Z_A2_12 a) ∧
    (P ≠ T '' a2Set a → 2*e_lat Z_A2_6 Z_A2_12 a < localEnergy P x) := by
  classical
  have ha0 : 0 < a := by linarith
  let loc (i : Site) := T (a • a2Vec i.1 i.2)
  have hrange : T '' a2Set a = range loc := by rw [a2Set, ← range_comp]; rfl
  rw [hrange] at hP ⊢
  obtain ⟨p,rfl⟩ := hP hx
  let loc' (d : Site) := loc (p+d)
  have hsur : range loc' = range loc := by
    ext z
    constructor
    · rintro ⟨d,rfl⟩; exact ⟨p+d,rfl⟩
    · rintro ⟨q,rfl⟩; exact ⟨q-p,by simp [loc',add_comm p]⟩
  have hnorm (d : Site) : ‖loc' d-loc p‖ = ‖a • a2Vec d.1 d.2‖ := by
    rw [← dist_eq_norm, show loc' d = T (a • a2Vec (p+d).1 (p+d).2) from rfl,
      show loc p = T (a • a2Vec p.1 p.2) from rfl, hT.dist_eq, dist_eq_norm, ← smul_sub]
    congr 2
    ext j
    fin_cases j <;> simp [a2Vec] <;> ring
  have hinj : Function.Injective loc' := by
    intro d e h
    have he := smul_right_injective _ ha0.ne' (hT.injective h)
    have h1 := congrArg (fun x : Point2 => x 1) he
    have h0 := congrArg (fun x : Point2 => x 0) he
    simp [a2Vec, Prod.fst_add, Prod.snd_add] at h1 h0
    rw [h1] at h0
    exact Prod.ext (by exact_mod_cast add_left_cancel (add_right_cancel h0)) h1
  let D := loc' ⁻¹' P
  have hImage : loc' '' D = P := Set.image_preimage_eq_of_subset (hsur ▸ hP)
  have hlocal : localEnergy P (loc p) = ∑' d, D.indicator (latticePair a) d := by
    unfold localEnergy
    rw [← hImage, tsum_image (s := D) (fun y : Point2 => ljPotential ‖y-loc p‖) hinj.injOn,
      ← tsum_subtype D (latticePair a)]
    exact tsum_congr (fun d => congrArg ljPotential (hnorm d))
  have hn {d : Site} (hd : d ≠ 0) : latticePair a d < 0 := by
    have hq := quad_pos ⟨d,hd⟩
    let q := (a2QuadForm d.1 d.2).toNat
    have hcast : (q : ℝ) = (a2QuadForm d.1 d.2 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (a2QuadForm_nonneg d.1 d.2)
    have hq1 : 1 ≤ q := by exact_mod_cast (show (0:ℝ) < q by rwa [hcast])
    have h := a2_pair_potential_strictly_neg ha hq1
    simpa [latticePair, norm_smul, abs_of_pos ha0, hcast, ← a2Vec_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h
  have hs := latticePair_hasSum ha0
  constructor
  · intro hfull
    have hD : D = univ := Set.eq_univ_of_forall fun d => by
      change loc' d ∈ P
      rw [hfull, ← hsur]
      exact mem_range_self d
    rw [hlocal, hD, Set.indicator_univ, hs.tsum_eq]
  intro hproper
  obtain ⟨z,hz,hzP⟩ := Set.exists_of_ssubset (Set.ssubset_iff_subset_ne.mpr ⟨hP,hproper⟩)
  rw [← hsur] at hz
  obtain ⟨d,rfl⟩ := hz
  have hd : d ≠ 0 := by rintro rfl; exact hzP (by simpa [loc'] using hx)
  rw [hlocal, ← hs.tsum_eq]
  apply hs.summable.tsum_lt_tsum (i := d) _ _ (hs.summable.indicator D)
  · intro j
    by_cases hj : j ∈ D
    · simp [Set.indicator_of_mem hj]
    · rw [Set.indicator_of_notMem hj]
      exact (hn (fun he => hj (by simpa [D,loc',he] using hx))).le
  · rw [Set.indicator_of_notMem (show d ∉ D from hzP)]
    exact hn hd

/-- Per-particle energy for a cell containing the sites indexed by the motif. -/
def motifEnergy {M : ℕ} (P : Set Point2) (motif : Fin M → Point2) : ℝ :=
  (∑ i, localEnergy P (motif i)) / (2*M)

theorem proper_a2_sublattice_strictly_higher_energy {a : ℝ} (ha : 891/1000 ≤ a)
    {o u v : Point2} (hu : ‖u‖ = a) (hv : ‖v‖ = a) (huv : ‖u-v‖ = a)
    {P : Set Point2} (hP : P ⊂ a2Grid o u v) {M : ℕ} (hM : 0 < M)
    (motif : Fin M → Point2) (hmem : ∀ i, motif i ∈ P) :
    e_lat Z_A2_6 Z_A2_12 a < motifEnergy P motif := by
  obtain ⟨T,hT,hgrid⟩ := frame_isometry (by linarith : 0 < a) o u v hu hv huv
  rw [hgrid] at hP
  have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have he := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (i : Fin M) _ => (local_grid_comparison ha hT hP.le (hmem i)).2 hP.ne)
  rw [motifEnergy, lt_div_iff₀ (by positivity)]
  simpa [mul_comm, mul_assoc, mul_left_comm] using he

/-- A full-rank period lattice and a nonredundant motif in its quotient. -/
structure PeriodicConfiguration (M : ℕ) where
  periods : Module.Basis (Fin 2) ℝ Point2
  motif : Fin M → Point2
  distinctCosets : ∀ i j : Fin M, ∀ m n : ℤ,
    motif i = motif j + (m : ℝ) • periods 0 + (n : ℝ) • periods 1 → i = j

def PeriodicConfiguration.sites {M : ℕ} (C : PeriodicConfiguration M) : Set Point2 :=
  {x | ∃ i, x ∈ a2Grid (C.motif i) (C.periods 0) (C.periods 1)}

def PeriodicConfiguration.energy {M : ℕ} (C : PeriodicConfiguration M) : ℝ :=
  motifEnergy C.sites C.motif

theorem a2_periodic_global_uniqueness {a : ℝ} (ha : 98/100 ≤ a)
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12)
    (hd : ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ ‖x-y‖^2 = (q:ℝ)*a^2) :
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set a := by
  classical
  have he := e_tri_lt_neg_thirteen_fourths
  let P := C.sites
  have ha0 : 0 < a := by linarith
  have hm (i) : C.motif i ∈ P := ⟨i, 0, 0, by simp⟩
  have hs (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hxy : x ≠ y) :
      ∃ q : ℕ, 1 ≤ q ∧ q ≠ 2 ∧ ‖x-y‖^2 = (q:ℝ)*a^2 := by
    obtain ⟨q,hq,hr,h⟩ := hd x hx y hy hxy
    refine ⟨q,hq,?_,h⟩
    rintro rfl
    norm_num [mod36Residues] at hr
  have hsep (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : x ≠ y) : a ≤ ‖x-y‖ := by
    obtain ⟨q,hq,_,h⟩ := hs x hx y hy hne
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hq' (sq_nonneg a), norm_nonneg (x-y)]
  have hgap (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : y ≠ x) (hneq : ‖y-x‖ ≠ a) :
      Real.sqrt 3*a ≤ ‖y-x‖ := by
    obtain ⟨q,hq,h2,h⟩ := hs y hy x hx hne
    have h1 : q ≠ 1 := by rintro rfl; simp at h; exact hneq ((sq_eq_sq₀ (norm_nonneg _) ha0.le).mp h)
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num),h]
    exact mul_le_mul_of_nonneg_right hq' (sq_nonneg a)
  have htriangle : ∃ o ∈ P, ∃ u ∈ P, ∃ v ∈ P,
      ‖u-o‖ = a ∧ ‖v-o‖ = a ∧ ‖u-v‖ = a := by
    by_contra hnone
    have hnear (x) (hx : x ∈ P) (s : Finset Point2)
        (h : ∀ y ∈ s, y ∈ P ∧ ‖y-x‖ = a) : s.card ≤ 3 := by
      by_contra! hcard
      obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
        (α := Fin 4) (β := ↥s) (by simpa using (show 4 ≤ s.card by omega))
      let y (i : Fin 4) := (j i : Point2)
      have hy (i) := h (y i) (j i).2
      obtain ⟨i,k,_,hik⟩ := four_neighbors_force_equilateral_triangle ha0 x y
        (fun i => (hy i).2) (fun i k hik =>
          hs _ (hy i).1 _ (hy k).1 ((Subtype.val_injective.comp j.injective).ne hik))
      exact hnone ⟨x,hx,y i,(hy i).1,y k,(hy k).1,(hy i).2,(hy k).2,hik⟩
    have hrow (i : Fin M) : -(13/2 : ℝ) < localEnergy P (C.motif i) := by
      obtain ⟨_,hl,ht⟩ := no_equilateral_local_energy_lower_bound ha P (C.motif i) (hm i)
        hsep (hnear _ (hm i)) (hgap _ (hm i))
      exact ht.trans_le hl
    have : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hrow i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hc : -(13/4 : ℝ) < C.energy := by
      change -(13/4 : ℝ) < (∑ i, localEnergy P (C.motif i)) / (2*(M:ℝ))
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  obtain ⟨o,ho,u,hu,v,hv,huo,hvo,huv⟩ := htriangle
  have hgrid : P ⊆ a2Grid o (u-o) (v-o) :=
    equilateral_triangle_forces_a2_sublattice ha0 P (fun x hx y hy hxy => by
      obtain ⟨q,hq,_,h⟩ := hs x hx y hy hxy; exact ⟨q,hq,h⟩) ho hu hv huo hvo huv
  have hdiff : ‖(u-o)-(v-o)‖ = a := by simpa using huv
  obtain ⟨T,hT,himg⟩ := frame_isometry ha0 o (u-o) (v-o) huo hvo hdiff
  refine ⟨T,hT,?_⟩
  rw [← himg]
  apply hgrid.antisymm
  by_contra h
  have hstrict := proper_a2_sublattice_strictly_higher_energy (by linarith : 891/1000 ≤ a)
    huo hvo hdiff (show P ⊂ a2Grid o (u-o) (v-o) from ⟨hgrid,h⟩) hM C.motif hm
  have hopt := (a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).1 a ha0
  change e_lat _ _ _ < C.energy at hstrict
  linarith

theorem a2_periodic_optimal_spacing {a : ℝ} (ha : 98/100 ≤ a)
    {M : ℕ} (hM : 0 < M) (C : PeriodicConfiguration M)
    (henergy : C.energy = e_tri Z_A2_6 Z_A2_12)
    (hd : ∀ x ∈ C.sites, ∀ y ∈ C.sites, x ≠ y →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℤ) % 36 ∈ mod36Residues ∧ ‖x-y‖^2 = (q:ℝ)*a^2) :
    a = a_star Z_A2_6 Z_A2_12 ∧
    ∃ T : Point2 → Point2, Isometry T ∧ C.sites = T '' a2Set (a_star Z_A2_6 Z_A2_12) := by
  obtain ⟨T,hT,hP⟩ := a2_periodic_global_uniqueness ha hM C henergy hd
  have hrow (i) : localEnergy C.sites (C.motif i) = 2 * e_lat Z_A2_6 Z_A2_12 a :=
    (local_grid_comparison (by linarith : 891/1000 ≤ a) hT hP.le
      (show C.motif i ∈ C.sites from ⟨i,0,0,by simp⟩)).1 hP
  have he : C.energy = e_lat Z_A2_6 Z_A2_12 a := by
    simp only [PeriodicConfiguration.energy, motifEnergy, hrow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (M:ℝ) ≠ 0 by positivity]
  have hscale := ((a2_optimal_scaling_energy _ _ Z_A2_6_pos Z_A2_12_pos).2.2 a
    (by linarith)).mp (he.symm.trans henergy)
  exact ⟨hscale,T,hT,hscale ▸ hP⟩

end LJ2DAnalyticBridgeAndUniqueness
