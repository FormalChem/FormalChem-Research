module

public import FormalChemResearch.PerdewSunFx.Balance
public import FormalChemResearch.PerdewSunFx.Candidates
public import FormalChemResearch.PerdewSunFx.Laguerre
public import FormalChemResearch.PerdewSunFx.Sub120.Tail
public import FormalChemResearch.PerdewSunFx.Gram128
public import FormalChemResearch.PerdewSunFx.Grid128
public import FormalChemResearch.PerdewSunFx.Grid512
public import FormalChemResearch.PerdewSunFx.N2
public import FormalChemResearch.PerdewSunFx.Operators
public import FormalChemResearch.PerdewSunFx.Reduction
public import FormalChemResearch.PerdewSunFx.Scalar
public import FormalChemResearch.PerdewSunFx.SchurPSD
public import FormalChemResearch.PerdewSunFx.Sharp.Results
public import FormalChemResearch.PerdewSunFx.Slice
public import FormalChemResearch.PerdewSunFx.Trial

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
open scoped ENNReal

theorem spin_normalization (ρ : Space → ℝ≥0∞) (C : ℝ≥0∞) :
    C / (2 : ℝ≥0∞)^(1/3 : ℝ) * (∫⁻ x, (2 * ρ x)^(4/3 : ℝ)) =
      2 * (C * ∫⁻ x, ρ x ^ (4/3 : ℝ)) := by
  have h : (2 : ℝ≥0∞) ^ (4/3 : ℝ) = 2 * (2 : ℝ≥0∞) ^ (1/3 : ℝ) := by
    rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num, ENNReal.rpow_add _ _ (by simp) (by simp),
      ENNReal.rpow_one]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4/3)]
  rw [lintegral_const_mul' _ _ (by finiteness), h, ← mul_assoc, mul_comm 2
    ((2 : ℝ≥0∞) ^ (1/3 : ℝ)), ← mul_assoc, ENNReal.div_mul_cancel (by positivity)
      (by finiteness), mul_comm C, mul_assoc]

theorem unpolarized_of_finite {C : ℝ≥0∞} (hc : C ≠ 0) (h : ExchangeBound C)
    (φ : ℕ → Space → ℂ) (ν : ℕ → ℝ)
    (hp : ∀ n, Pauli (truncate φ n) (fun i => ν i.val)) :
    2 * spectralMass φ ≤ C / (2 : ℝ≥0∞)^(1/3 : ℝ) *
      (∫⁻ x, (2 * spectralDensity φ x) ^ (4/3 : ℝ)) := by
  rw [spin_normalization]
  exact mul_le_mul_right (countable_of_finite φ hc h ν hp) 2

theorem enhancement_of_dual {n : ℕ} (φ : Fin n → Space → ℂ) (ν : Fin n → ℝ)
    (hp : Pauli φ ν) (hm : 0 < ∫ x, density φ x ^ (4/3 : ℝ))
    (w : DualWitness φ D512.budget) :
    -fockExchange φ / (dirac * ∫ x, density φ x ^ (4/3 : ℝ)) < 1.174 :=
  enhancement_of_bound hm (w.fock_bound hp)

end FormalChemResearch.PerdewSunFx
