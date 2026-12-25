module

public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSSphere
public import FormalChemResearch.UniversalIonization.Shell.AdaptiveScreening

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Adaptive
open OAI.CoulombAtom Universal MeasureTheory Filter Set
open scoped Real Topology ENNReal
noncomputable section
set_option maxHeartbeats 900000

def lossKernel (d s : ℝ) := (Iic d).indicator (fun r => 1/r - 1/d) s

theorem loss_integral (y : Space) {d : ℝ} (hd : 0 < d) :
    (∫ x : Space, lossKernel d ‖x-y‖) = 2*Real.pi/3*d^2 := by
  rw [integral_sub_right_eq_self (μ := volume) (fun x : Space => lossKernel d ‖x‖) y,
    integral_radial,← shell_integral hd,intervalIntegral.integral_of_le hd.le,integral_const_mul]
  unfold lossKernel
  simp_rw [← indicator_mul_left (Iic d) (fun r => 1/r - 1/d) (fun s => s^2)]
  rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hp := hs.1
  field_simp

theorem loss_eq (y z : Space) (hne : z ≠ y) {d : ℝ} (hd : 0 < d) :
    1/‖z-y‖ - (∫ u, 1/‖u-z‖ ∂hpsSphere y d) = lossKernel d ‖z-y‖ ∧
      0 ≤ lossKernel d ‖z-y‖ := by
  rw [hpsSphere_newton y z hd]
  rcases le_or_gt ‖z-y‖ d with hl|hl
  · rw [max_eq_left hl,lossKernel,indicator_of_mem (mem_Iic.mpr hl)]
    exact ⟨rfl,sub_nonneg.mpr (one_div_le_one_div_of_le (norm_sub_pos_iff.mpr hne) hl)⟩
  simp [max_eq_right hl.le,lossKernel,hl.not_ge]

theorem density_loss {Z : ℝ} (hz : 0 < Z) {ρ : Space → ℝ}
    (hρ : ∀ᵐ z ∂volume, ρ z ≤ Coherent.tfDensity * (Z/‖z‖) * √(Z/‖z‖))
    (y : Space) (hy : y ≠ 0)
    (hi' : Integrable (fun z : Space => ρ z * lossKernel (radius Z ‖y‖) ‖z-y‖)) :
    (∫ z, ρ z * lossKernel (radius Z ‖y‖) ‖z-y‖) ≤ mismatchCap Z ‖y‖ := by
  let d := radius Z ‖y‖
  let C := Coherent.tfDensity * (2*(Z/‖y‖)) * √(2*(Z/‖y‖))
  have hp := norm_pos_iff.mpr hy
  have hd : 0 < d := radius_pos hz hp
  have hi : Integrable (fun z : Space => lossKernel d ‖z-y‖) := by
    by_contra h
    exact (by positivity : 0 < 2*Real.pi/3*d^2).ne'
      ((loss_integral y hd).symm.trans (integral_undef h))
  refine (integral_mono_ae hi' (hi.const_mul C) ?_).trans_eq ?_
  · filter_upwards [hρ, volume.ae_ne y] with z h hz'
    by_cases hdist : ‖z-y‖ ≤ d
    · have hhalf : d ≤ ‖y‖/2 := min_le_left _ _
      have ht : ‖y‖ ≤ ‖z‖ + ‖z-y‖ := by
        exact norm_le_norm_add_norm_sub z y
      have hn : 0 < ‖z‖ := by linarith
      have hb : Z/‖z‖ ≤ 2*(Z/‖y‖) := by
        field_simp
        linarith
      apply mul_le_mul_of_nonneg_right _ (loss_eq y z hz' hd).2
      refine h.trans ?_
      unfold C Coherent.tfDensity
      gcongr
    · unfold d at hdist; simp [lossKernel,d,hdist]
  · rw [integral_const_mul,loss_integral y hd]
    unfold C d mismatchCap
    ring

-- A uniform bound for increasing nonnegative truncated pair sums also
-- proves integrability of their limit at threshold.
theorem monotone_expectation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {F : α → ℝ} {C : ℝ} (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n a, 0 ≤ f n a) (hm : ∀ a, Monotone fun n => f n a)
    (ht : ∀ a, Tendsto (fun n => f n a) atTop (𝓝 (F a)))
    (hc : ∀ n, (∫ a, f n a ∂μ) ≤ C) :
    Integrable F μ ∧ (∫ a, F a ∂μ) ≤ C := by
  have ht' := ae_of_all μ ht
  have hu : Integrable F μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) ht',?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ fun a => ge_of_tendsto' (ht a) (fun n => hn n a))]
    have he := lintegral_tendsto_of_tendsto_of_monotone
      (f := fun n a => ENNReal.ofReal (f n a)) (F := fun a => ENNReal.ofReal (F a))
      (fun n => (hi n).aemeasurable.ennreal_ofReal)
      (ae_of_all μ fun a _ _ h => ENNReal.ofReal_le_ofReal (hm a h))
      (ae_of_all μ fun a => (ENNReal.continuous_ofReal.tendsto _).comp (ht a))
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    refine le_of_tendsto' he fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all μ (hn n))]
    exact ENNReal.ofReal_le_ofReal (hc n)
  exact ⟨hu,le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone hi hu (ae_of_all μ hm) ht') hc⟩

end
end AtomicIonization.Unconditional.Screening.Adaptive
