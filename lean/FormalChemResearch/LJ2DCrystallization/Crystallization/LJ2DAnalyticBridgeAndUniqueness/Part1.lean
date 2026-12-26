module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJMod36AtomicCert

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set LJBochnerKernel
open scoped Topology BigOperators

noncomputable section

namespace LJ2DAnalyticBridgeAndUniqueness

/-! ## Radial Fourier inversion -/


def atom (z : ℂ) (x : Point2) : ℂ :=
  Complex.exp (-Real.pi * z * (‖x‖ : ℂ) ^ 2)

def phase (x ξ : Point2) : ℝ := 2 * Real.pi * inner ℝ x ξ

theorem inv_param_pos {z : ℂ} (hz : 0 < z.re) :
    0 < ((Real.pi : ℂ) * z⁻¹).re := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [Complex.re_ofReal_mul, Complex.inv_re]
  exact mul_pos Real.pi_pos (div_pos hz (Complex.normSq_pos.mpr hn))

theorem atom_int {z : ℂ} (hz : 0 < z.re) :
    Integrable (atom z⁻¹) := by
  unfold atom
  simpa [neg_mul] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (inv_param_pos hz) 0 (0 : Point2)

theorem phase_atom_int {z : ℂ} (hz : 0 < z.re) (c : ℂ) (x : Point2) :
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

def heat (α : ℝ) (ξ : Point2) : ℝ :=
  α⁻¹ * Real.exp (-Real.pi * α⁻¹ * ‖ξ‖ ^ 2)

theorem heat_pair {α : ℝ} (hα : 0 < α) :
    Integrable (heat α) ∧ ∀ x : Point2, Real.exp (-Real.pi * α * ‖x‖ ^ 2) =
      ∫ ξ, heat α ξ * Real.cos (phase x ξ) := by
  unfold heat
  have h := gaussian_atom_cosine_inversion 1 (α : ℂ) hα
  simpa only [one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re, heat, phase] using h

def laplaceKernel (A B α : ℝ) (ξ : Point2) : ℝ := wTilde A B α * heat α ξ

theorem short_as_alpha (A B : ℝ) (ξ : Point2) :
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

theorem laplaceKernel_integrable (A B : ℝ) :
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

theorem integrable_atomic_sum {ι : Type*} [Countable ι] {F : ι → Point2 → ℝ}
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

theorem quad_pos (p : A2Index) : 0 < (a2QuadForm p.1.1 p.1.2 : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (a2QuadForm_nonneg _ _) (fun h =>
    p.2 (Prod.ext ((a2QuadForm_eq_zero_iff _ _).mp h.symm).1
      ((a2QuadForm_eq_zero_iff _ _).mp h.symm).2))

theorem epstein_summable (s : ℕ) (hs : 1 < s) :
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

abbrev Site := ℤ × ℤ

def site (i : ℕ) : Site := (i.unpair.1, i.unpair.2)

theorem site_inj : Function.Injective site := by
  intro i j h
  apply Nat.pairEquiv.symm.injective
  change i.unpair = j.unpair
  have h₁ : (i.unpair.1 : ℤ) = j.unpair.1 := congrArg Prod.fst h
  have h₂ : (i.unpair.2 : ℤ) = j.unpair.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)

def patch (N : ℕ) : Finset Site := (Finset.range N).image site

theorem card_patch (N : ℕ) : (patch N).card = N := by
  rw [patch, Finset.card_image_of_injective _ site_inj, Finset.card_range]

def overlap (N : ℕ) (d : Site) : Finset Site := (patch N).filter (fun p => p+d ∈ patch N)

theorem mem_patch {N : ℕ} {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxs : x < N.sqrt) (hys : y < N.sqrt) : (x,y) ∈ patch N := by
  refine Finset.mem_image.mpr ⟨Nat.pair x.toNat y.toNat, Finset.mem_range.mpr ?_, ?_⟩
  · apply (Nat.pair_lt_max_add_one_sq _ _).trans_le
    apply le_trans _ (Nat.sqrt_le' N)
    apply Nat.pow_le_pow_left
    omega
  · simp [site, hx, hy]

theorem overlap_lower (N : ℕ) (d : Site) :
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

def density (N : ℕ) (d : Site) : ℝ := ((overlap N d).card : ℝ) / N

theorem density_le_one (N : ℕ) (d : Site) : density N d ≤ 1 := by
  by_cases h : N = 0
  · simp [density, h]
  · rw [density, div_le_one (by positivity)]
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_patch N)

theorem density_tendsto (d : Site) : Tendsto (density · d) atTop (𝓝 1) := by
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

def latticePair (a : ℝ) (p : Site) : ℝ := ljPotential ‖a • a2Vec p.1 p.2‖

theorem latticePair_formula {a : ℝ} (ha : 0 < a) (p : Site) :
    latticePair a p = a⁻¹ ^ 12 * ((a2QuadForm p.1 p.2 : ℝ))⁻¹ ^ 6 -
      2 * a⁻¹ ^ 6 * ((a2QuadForm p.1 p.2 : ℝ))⁻¹ ^ 3 := by
  simp only [latticePair, ljPotential, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    mul_inv_rev, mul_pow, ← a2Vec_norm_sq, ← inv_pow]
  ring

theorem latticePair_hasSum {a : ℝ} (ha : 0 < a) :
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

theorem patch_energy_sum {a : ℝ} (N : ℕ) :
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

theorem translated_row (s : Finset Site) (p : Site) (F : Site → ℝ) :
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

theorem patch_energy_density {a : ℝ} (ha : 0 < a) (N : ℕ) :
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

theorem unit_triangle_integer_coords (u v w : Point2)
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

theorem disk_area (x : Point2) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r^2 * Real.pi := by
  simp [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal, hr, Real.pi_pos.le]

end LJ2DAnalyticBridgeAndUniqueness
end
