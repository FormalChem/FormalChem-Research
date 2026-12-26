module

public import FormalChemResearch.PerdewSunFx.Trace
public import FormalChemResearch.PerdewSunFx.Marginal

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory
open scoped ENNReal

noncomputable section

@[expose] def finiteMoment {n : ℕ} (u : Fin n → Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, (ENNReal.ofReal (density u x)) ^ (4/3 : ℝ)

@[expose] def spectralDensity (φ : ℕ → Space → ℂ) (x : Space) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖φ i x‖^2)

@[expose] def spectralMoment (φ : ℕ → Space → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, spectralDensity φ x ^ (4/3 : ℝ)

@[expose] def ExchangeBound (C : ℝ≥0∞) : Prop :=
  ∀ {n : ℕ} (u : Fin n → Space → ℂ) (ν : Fin n → ℝ), Pauli u ν →
    exchangeMass u ≤ C * finiteMoment u

variable (φ : ℕ → Space → ℂ)

theorem truncated_moment_le (n : ℕ) :
    finiteMoment (truncate φ n) ≤ spectralMoment φ := by
  apply lintegral_mono
  intro x
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  unfold density truncate spectralDensity
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖φ i x‖^2),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact sum_le_tsum _

/-- Finite-rank exchange propagates to the spectral representation even if
the trace diverges. Infinite moment is separated before taking real parts. -/
theorem countable_of_finite {C : ℝ≥0∞} (hc : C ≠ 0) (bound : ExchangeBound C)
    (ν : ℕ → ℝ) (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    spectralMass φ ≤ C * spectralMoment φ := by
  by_cases ht : spectralMoment φ = ∞
  · rw [ht, ENNReal.mul_top hc]
    exact le_top
  have hi (i : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (‖φ i x‖ ^ 2)) volume := by
    let j : Fin (i+1) := ⟨i, by omega⟩
    have h := ((hp (i+1)).transition j j).aemeasurable.norm.ennreal_ofReal
    simpa [truncate, j, sq] using h
  have hd : AEMeasurable (spectralDensity φ) volume := AEMeasurable.tsum hi
  have hs : ∀ᵐ x, Summable (fun i => ‖φ i x‖ ^ 2) := by
    filter_upwards [ae_lt_top' (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hd)
      ht] with x hx
    have hf : spectralDensity φ x ≠ ∞ := by
      intro he
      change spectralDensity φ x ^ (4/3 : ℝ) < ∞ at hx
      rw [he, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 4/3)] at hx
      exact lt_irrefl _ hx
    unfold spectralDensity at hf
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hf
  refine countable_transfer φ _ ?_ (fun n => (hp n).coulomb_measurable) (fun n =>
    (bound _ _ (hp n)).trans (mul_le_mul_right (truncated_moment_le φ n) C))
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with p hx hy
  exact spectral_summable φ hx hy

end
end FormalChemResearch.PerdewSunFx
