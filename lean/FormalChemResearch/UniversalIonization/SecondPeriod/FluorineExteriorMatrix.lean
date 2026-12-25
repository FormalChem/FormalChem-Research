module

public import FormalChemResearch.UniversalIonization.SecondPeriod.FluorineExteriorMatrix.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.SecondPeriod.FluorineExterior
open Finset
open scoped BigOperators
noncomputable section
open MeasureTheory Set intervalIntegral
/-- Neumann bracketing at 5 followed by nodal interpolation on the finite part. -/
theorem exterior_matrix_comparison {ell : ℕ} {τ : ℚ}
    (hτ : (τ : ℝ) ≤ -1813/1000) (h : ∀ k : Fin 768, CellValid ell τ k)
    (fg : RadialState) : comparisonMatrix ell τ (samples fg.val.1) ≤ radialEnergy ell τ fg := by
  obtain ⟨h0, hf, _, hg, hFTC⟩ := fg.property
  have hm : Monotone (fun k : ℕ => (grid k : ℝ)) := by
    intro i j hij
    exact (Rat.cast_le (K := ℝ)).2 (grid_mono h hij)
  have hs (k : ℕ) : innerRadius ≤ (grid k : ℝ) := by
    rw [← grid_start]
    exact hm (Nat.zero_le k)
  have hi (k : ℕ) : IntervalIntegrable (radialDensity ell τ fg) volume
      (grid k : ℝ) (grid (k+1) : ℝ) :=
    sample_interval (ell := ell) (τ := τ) fg (hs k) (hm (Nat.le_succ k))
  calc
    _ = _ := comparisonMatrix_assembled ell τ h0
    _ ≤ ∑ k ∈ range 768, ∫ r in (grid k : ℝ)..(grid (k+1) : ℝ), radialDensity ell τ fg r := by
      apply sum_le_sum
      intro k hk
      have hab := hm (Nat.le_succ k)
      apply cell_matrix_le (h ⟨k, mem_range.mp hk⟩) (hf.mono (fun _ hr => (hs k).trans hr.1))
        (derivative_integrable (hs k) hab hg)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          (memLp_interval (hs k) hab hg).integrable_sq)
      intro x hx y hy
      by_cases hxy : x ≤ y
      · exact hFTC x y ((hs k).trans hx.1) hxy
      · rw [intervalIntegral.integral_symm, hFTC y x ((hs k).trans hy.1) (le_of_not_ge hxy)]
        ring
    _ = ∫ r in innerRadius..5, radialDensity ell τ fg r := by
      rw [sum_integral_adjacent_intervals (fun k _ => hi k), grid_start, grid_end]
    _ ≤ radialEnergy ell τ fg := by
      have hh : innerRadius ≤ (5 : ℝ) := by norm_num [innerRadius]
      have hD := radialDensity_integrable ell τ fg
      have hT : IntegrableOn (radialDensity ell τ fg) (Ioi (5 : ℝ)) :=
        hD.mono_set (Ioi_subset_Ioi hh)
      have hT0 : 0 ≤ ∫ r in Ioi (5 : ℝ), radialDensity ell τ fg r := by
        apply setIntegral_nonneg measurableSet_Ioi
        intro r hr
        have hG := tail_gap ell (show 5 ≤ r from (mem_Ioi.mp hr).le) hτ
        unfold radialDensity
        exact add_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))
      unfold radialEnergy
      rw [← integral_interval_add_Ioi hD hT]
      exact le_add_of_nonneg_right hT0

end
end AtomicIonization.SecondPeriod.FluorineExterior
