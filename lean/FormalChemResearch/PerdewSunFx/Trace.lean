module

public import FormalChemResearch.PerdewSunFx.Countable

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory
open scoped ENNReal

variable (φ : ℕ → Space → ℂ)

theorem trace_density_finite
    (hi : ∀ i, Integrable (fun x => ‖φ i x‖ ^ 2))
    (ht : Summable (fun i => ∫ x, ‖φ i x‖ ^ 2)) :
    ∀ᵐ x, Summable (fun i => ‖φ i x‖ ^ 2) := by
  let g := fun i x => ENNReal.ofReal (‖φ i x‖ ^ 2)
  have hg (i : ℕ) : AEMeasurable (g i) volume := (hi i).aemeasurable.ennreal_ofReal
  have hf : (∫⁻ x, ∑' i, g i x) ≠ ∞ := by
    rw [lintegral_tsum hg]
    have e (i : ℕ) : (∫⁻ x, g i x) = ENNReal.ofReal (∫ x, ‖φ i x‖ ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal (hi i)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [e]
    exact ht.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hg) hf] with x hx
  simpa [g, ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hx.ne

theorem spectral_summable {x y : Space} (hx : Summable (fun i => ‖φ i x‖ ^ 2))
    (hy : Summable (fun i => ‖φ i y‖ ^ 2)) :
    Summable (fun i => φ i x * star (φ i y)) := by
  apply Summable.of_norm_bounded (hx.add hy)
  intro i
  rw [norm_mul, norm_star]
  nlinarith [sq_nonneg (‖φ i x‖ - ‖φ i y‖), sq_nonneg ‖φ i x‖, sq_nonneg ‖φ i y‖]

theorem trace_transfer (B : ℝ≥0∞)
    (hi : ∀ i, Integrable (fun x => ‖φ i x‖ ^ 2))
    (ht : Summable (fun i => ∫ x, ‖φ i x‖ ^ 2))
    (hmeas : ∀ n, AEMeasurable (coulombIntegrand (truncate φ n)) volume)
    (hb : ∀ n, exchangeMass (truncate φ n) ≤ B) :
    spectralMass φ ≤ B := by
  refine countable_transfer φ B ?_ hmeas hb
  have h := trace_density_finite φ hi ht
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
  exact spectral_summable φ hx hy

end FormalChemResearch.PerdewSunFx
