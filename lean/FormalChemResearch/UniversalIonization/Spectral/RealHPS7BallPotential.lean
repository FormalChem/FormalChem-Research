module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearRadialNewton
public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSKinetic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.HPS7Virial
open Universal MeasureTheory Set Screening SublinearCoulomb
noncomputable section
set_option maxHeartbeats 1200000

abbrev ballC : ℝ := 997690 / 2146689
abbrev ballE : ℝ := 3146689 / 4293378

/-- Constant volume density on the closed ball, normalized to mass n. -/
def source (n : ℕ) (R : ℝ) : Measure Position :=
  ENNReal.ofReal (3*n / (4*Real.pi*R^3)) •
    volume.restrict (Metric.closedBall (0 : Position) R)

instance (n : ℕ) (R : ℝ) : IsFiniteMeasure (source n R) := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Position) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem source_ac (n : ℕ) (R : ℝ) : source n R ≪ volume :=
  Measure.absolutelyContinuous_restrict.smul_left _

/-- Haar averaging keeps the radial law and makes Newton's formula applicable. -/
def ball (n : ℕ) (R : ℝ) := radialize (source n R)

instance (n : ℕ) (R : ℝ) : IsFiniteMeasure (ball n R) := by
  unfold ball
  infer_instance

variable {n : ℕ} {R : ℝ}

private theorem source_radial (n : ℕ) (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ x, f ‖x‖ ∂source n R) = 3*n / R^3 * ∫ s in Ioc 0 R, f s * s^2 := by
  have he (x : Position) : (Metric.closedBall (0 : Position) R).indicator
      (fun y => f ‖y‖) x = (Iic R).indicator f ‖x‖ := by
    simp [indicator, Metric.mem_closedBall]
  rw [source,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    ← integral_indicator measurableSet_closedBall]
  simp_rw [he]
  rw [integral_radial ((Iic R).indicator f)]
  simp_rw [← indicator_mul_left (Iic R) f (fun s => s^2)]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  field_simp

theorem ball_radial (n : ℕ) (hR : 0 < R) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f ‖x‖ ∂ball n R) = 3*n / R^3 * ∫ s in Ioc 0 R, f s * s^2 := by
  have he (μ : Measure Position) : (∫ x, f ‖x‖ ∂μ) = ∫ r, f r ∂radii μ :=
    (integral_map measurable_norm.aemeasurable hf.aestronglyMeasurable).symm
  rw [he, ball, radii_radialize, ← he, source_radial n hR]

theorem ball_mass (n : ℕ) (hR : 0 < R) : (ball n R).real univ = n := by
  have h := ball_radial n hR (f := fun _ => 1) measurable_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul,
    ← intervalIntegral.integral_of_le hR.le, integral_pow] at h
  rw [h]
  norm_num
  field_simp

theorem ball_second (n : ℕ) (hR : 0 < R) :
    (∫ x, ‖x‖^2 ∂ball n R) = 3*n*R^2/5 := by
  rw [ball_radial n hR (f := fun s => s^2) (by fun_prop)]
  simp_rw [← pow_add]
  rw [← intervalIntegral.integral_of_le hR.le,integral_pow]
  norm_num
  field_simp

private theorem source_support (n : ℕ) (R : ℝ) :
    ∀ᵐ x ∂source n R, ‖x‖ ≤ R := by
  have h : source n R ≪ volume.restrict (Metric.closedBall (0 : Position) R) :=
    Measure.AbsolutelyContinuous.rfl.smul_left _
  filter_upwards [h.ae_le (ae_restrict_mem measurableSet_closedBall)] with x hx
  simpa [Metric.mem_closedBall] using hx

theorem ball_support (n : ℕ) (R : ℝ) : ∀ᵐ x ∂ball n R, ‖x‖ ≤ R := by
  have h (μ : Measure Position) : (∀ᵐ x ∂μ, ‖x‖ ≤ R) ↔ ∀ᵐ s ∂radii μ, s ≤ R :=
    (ae_map_iff measurable_norm.aemeasurable measurableSet_Iic).symm
  rw [h, ball, radii_radialize, ← h]
  exact source_support n R

private theorem outer_integral {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ s in Ioc r R, 1 / max r s * s^2) = (R^2-r^2)/2 := by
  rw [← integral_id,intervalIntegral.integral_of_le hrR]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs0 := hr.trans_lt hs.1
  rw [max_eq_right hs.1.le]
  field_simp

theorem source_attraction (n : ℕ) (hR : 0 < R) :
    attraction (source n R) = 3*n/(2*R) := by
  rw [attraction,source_radial n hR (fun s => 1/s)]
  have he : (∫ s in Ioc 0 R, 1 / s * s^2) = (R^2-0^2)/2 := by
    rw [← outer_integral le_rfl hR.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs => by rw [max_eq_right hs.1.le]
  rw [he]
  field_simp
  ring

private theorem source_integrable (hn : 0 < n) (hR : 0 < R) :
    Integrable (fun x => 1 / ‖x‖) (source n R) :=
  Integrable.of_integral_ne_zero ((source_attraction n hR).trans_ne (by positivity))

theorem ball_bound (hn : 0 < n) (hR : 0 < R) :
    BoundedPotential (ball n R) (3*n/(2*R)) := by
  rw [← source_attraction n hR]
  exact radial_bound (source_ac n R) (source_integrable hn hR)

private theorem inner_integral {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in Ioc 0 r, 1 / max r s * s^2) = r^2/3 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp
  have he : (∫ s in Ioc 0 r, 1 / max r s * s^2) = ∫ s in Ioc 0 r, 1 / r * s^2 :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hs => by rw [max_eq_left hs.2]
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hr, integral_pow]
  norm_num
  field_simp

private theorem radial_split {r : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ s in Ioc 0 R, 1 / max r s * s^2) = r^2/3 + (R^2-r^2)/2 := by
  rcases hr.eq_or_lt with h|h
  · subst r
    rw [outer_integral le_rfl hrR]
    ring
  have hc : Continuous (fun s => 1 / max r s * s^2) :=
    (continuous_const.div (continuous_const.max continuous_id)
      (fun _ => (h.trans_le (le_max_left _ _)).ne')).mul (continuous_id.pow 2)
  rw [← inner_integral hr,← outer_integral hr hrR,
    ← intervalIntegral.integral_of_le hr,← intervalIntegral.integral_of_le hrR,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _),intervalIntegral.integral_of_le (hr.trans hrR)]

private theorem newton (hn : 0 < n) (hR : 0 < R) (x : Position) :
    potential (ball n R) x = 3*n / R^3 * ∫ s in Ioc 0 R, 1 / max ‖x‖ s * s^2 := by
  rw [ball, radial_newton (source_ac _ _) (source_integrable hn hR), radii,
    integral_map measurable_norm.aemeasurable
      (by apply Measurable.aestronglyMeasurable; fun_prop)]
  exact source_radial n hR (fun s => 1 / max ‖x‖ s)

theorem ball_inside (hn : 0 < n) (hR : 0 < R) {x : Position} (hx : ‖x‖ ≤ R) :
    potential (ball n R) x = 3*n/(2*R) - n/(2*R^3)*‖x‖^2 := by
  rw [newton hn hR, radial_split (norm_nonneg _) hx]
  field_simp
  ring

theorem ball_outside (hn : 0 < n) (hR : 0 < R) {x : Position} (hx : R ≤ ‖x‖) :
    potential (ball n R) x = n / ‖x‖ := by
  have he : (∫ s in Ioc 0 R, 1 / max ‖x‖ s * s^2) = ∫ s in Ioc 0 R, 1 / ‖x‖ * s^2 :=
    setIntegral_congr_fun measurableSet_Ioc fun _ hs => by rw [max_eq_left (hs.2.trans hx)]
  rw [newton hn hR, he, integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
    integral_pow]
  have hx0 := hR.trans_le hx
  norm_num
  field_simp

theorem ball_tangent (hn : 0 < n) (hR : 0 < R) (x : Position) :
    3*n/(2*R) - n/(2*R^3)*‖x‖^2 ≤ potential (ball n R) x := by
  rcases le_total ‖x‖ R with h|h
  · exact (ball_inside hn hR h).ge
  rw [ball_outside hn hR h]
  have ht := mul_le_mul_of_nonneg_left (inv_ge_cubic_tangent (hR.trans_le h) hR)
    (Nat.cast_nonneg (α := ℝ) n)
  convert ht using 1 <;> ring

theorem ball_self (hn : 0 < n) (hR : 0 < R) :
    cross (ball n R) (ball n R) / 2 = 3*(n : ℝ)^2/(5*R) := by
  have hi : Integrable (fun x => ‖x‖^2) (ball n R) :=
    Integrable.of_integral_ne_zero ((ball_second n hR).trans_ne (by positivity))
  have he := (ball_support n R).mono fun _ hx => ball_inside hn hR hx
  rw [cross_potential (ball_bound hn hR),integral_congr_ae he,
    integral_sub (integrable_const _) (hi.const_mul _),integral_const,smul_eq_mul,
    ball_mass n hR,integral_const_mul,ball_second n hR]
  field_simp
  ring

end
end AtomicIonization.Unconditional.HPS7Virial
