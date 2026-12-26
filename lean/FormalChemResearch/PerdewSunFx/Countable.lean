module

public import FormalChemResearch.PerdewSunFx.Model

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

variable (φ : ℕ → Space → ℂ)

@[expose] def truncate (n : ℕ) (i : Fin n) : Space → ℂ := φ i.val

def spectralKernel (p : Space × Space) : ℂ :=
  ∑' i, φ i p.1 * star (φ i p.2)

def spectralMass : ℝ≥0∞ :=
  (∫⁻ p : Space × Space, ENNReal.ofReal (‖spectralKernel φ p‖^2 / ‖p.1 - p.2‖)) / 2

theorem spectral_limit (p : Space × Space)
    (h : Summable (fun i => φ i p.1 * star (φ i p.2))) :
    Tendsto (fun n => exchangeKernel (truncate φ n) p.1 p.2) atTop (𝓝 (spectralKernel φ p)) := by
  simpa only [exchangeKernel, truncate, spectralKernel, ← Fin.sum_univ_eq_sum_range] using
    h.hasSum.tendsto_sum_nat

/-- Fatou transfer with a common extended upper bound. No finite trace assumption. -/
theorem countable_transfer (B : ℝ≥0∞)
    (hs : ∀ᵐ p : Space × Space, Summable (fun i => φ i p.1 * star (φ i p.2)))
    (hmeas : ∀ n, AEMeasurable (coulombIntegrand (truncate φ n)) volume)
    (hb : ∀ n, exchangeMass (truncate φ n) ≤ B) :
    spectralMass φ ≤ B := by
  let f := fun n p => ENNReal.ofReal (coulombIntegrand (truncate φ n) p)
  have hlim : ∀ᵐ p : Space × Space, ENNReal.ofReal
      (‖spectralKernel φ p‖ ^ 2 / ‖p.1 - p.2‖) = liminf (fun n => f n p) atTop := by
    filter_upwards [hs] with p hp
    exact (ENNReal.tendsto_ofReal (((spectral_limit φ p hp).norm.pow 2).div_const
      ‖p.1 - p.2‖)).liminf_eq.symm
  rw [spectralMass, lintegral_congr_ae hlim, ENNReal.div_le_iff (by simp) (by simp)]
  refine (lintegral_liminf_le' (f := f) (fun n =>
    (hmeas n).ennreal_ofReal)).trans ?_
  apply liminf_le_of_le
  · isBoundedDefault
  · intro b h
    obtain ⟨n, hn⟩ := h.exists
    exact hn.trans ((ENNReal.div_le_iff (by simp) (by simp)).mp (hb n))

end
end FormalChemResearch.PerdewSunFx
