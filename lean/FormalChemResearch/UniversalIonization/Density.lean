module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


open FormalChem.QuantumChemistry.VirialTheorem (Space)
open Metric MeasureTheory Filter Set
open scoped Topology

def cumulative (ρ : Space → ℝ) (u : ℝ) := ∫ x in closedBall (0 : Space) u, ρ x

variable {ρ : Space → ℝ}

theorem cumulative_zero (ρ : Space → ℝ) : cumulative ρ 0 = 0 := by
  simp [cumulative]

theorem cumulative_mono (hi : Integrable ρ) (h : 0 ≤ᵐ[volume] ρ) :
    Monotone (cumulative ρ) := by
  intro u v huv
  exact setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae h)
    (Eventually.of_forall fun _ hx => closedBall_subset_closedBall huv hx)

theorem cumulative_continuous (hi : Integrable ρ) : Continuous (cumulative ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have h (r : ℝ) : cumulative ρ r = ∫ x, (closedBall (0 : Space) r).indicator ρ x :=
    (integral_indicator measurableSet_closedBall).symm
  unfold ContinuousAt
  rw [show cumulative ρ = _ from funext h]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ρ x‖)
    (Eventually.of_forall fun _ => hi.aestronglyMeasurable.indicator measurableSet_closedBall)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_) hi.norm ?_
  · simp only [indicator]
    split <;> simp
  · have hn : ∀ᵐ x : Space, dist x 0 ≠ u :=
      ae_iff.mpr (by simp only [not_not]; exact Measure.addHaar_sphere volume (0 : Space) u)
    filter_upwards [hn] with x hx
    apply tendsto_const_nhds.congr'
    rcases hx.lt_or_gt with hl | hg
    · filter_upwards [lt_mem_nhds hl] with r hr
      simp only [indicator, mem_closedBall, ite_eq_left hl.le, ite_eq_left hr.le]
    · filter_upwards [gt_mem_nhds hg] with r hr
      simp only [indicator, mem_closedBall, ite_eq_right hg.not_ge, ite_eq_right hr.not_ge]

theorem cumulative_attraction (hi : Integrable ρ) (h : 0 ≤ᵐ[volume] ρ)
    (hv : Integrable (fun x => ρ x/‖x‖)) {a : ℝ} (ha : 0 < a) :
    cumulative ρ a ≤ a * ∫ x, ρ x/‖x‖ := by
  rw [cumulative, ← integral_indicator measurableSet_closedBall, ← integral_const_mul]
  apply integral_mono_ae (hi.indicator measurableSet_closedBall) (hv.const_mul a)
  have hn : ∀ᵐ x : Space, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [h, hn] with x hx hne
  change 0 ≤ ρ x at hx
  by_cases hm : x ∈ closedBall (0 : Space) a
  · rw [indicator_of_mem hm, ← mul_div_assoc, le_div_iff₀ (norm_pos_iff.mpr hne)]
    rw [mem_closedBall, dist_zero_right] at hm
    rw [mul_comm a]
    exact mul_le_mul_of_nonneg_left hm hx
  · rw [indicator_of_notMem hm]
    positivity

end UniversalIonization
