module

public import FormalChemResearch.PerdewSunFx.Hole

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} (φ : Fin n → Space → ℂ)

/-- The squared norms are the occupation numbers when the orbitals
already incorporate the square roots of the occupations. -/
structure Pauli (ν : Fin n → ℝ) : Prop where
  range : ∀ i, ν i ∈ Set.Icc (0 : ℝ) 1
  transition : ∀ i j, Integrable (fun y => φ i y * star (φ j y))
  gram : ∀ i j, (∫ y, φ i y * star (φ j y)) = if i = j then (ν i : ℂ) else 0

variable {φ} {ν : Fin n → ℝ}

theorem Pauli.hole_integrable (h : Pauli φ ν) : Integrable (hole φ) := by
  have eq (p : Space × Space) : (hole φ p : ℂ) =
      ∑ ij, channel φ (fun _ => 1) ij p.1 * star (channel φ (fun _ => 1) ij p.2) := by
    simpa using hole_gram φ (fun _ => 1) p
  have hc (ij : Fin n × Fin n) : Integrable (channel φ (fun _ => 1) ij) := by
    exact (h.transition ij.2 ij.1).mul_const 1
  have hi : Integrable (fun p => (hole φ p : ℂ)) := by
    simp_rw [eq]
    rw [Measure.volume_eq_prod]
    apply integrable_finsetSum
    intro ij _
    exact (hc ij).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hc ij))
  exact hi.re

theorem Pauli.coulomb_measurable (h : Pauli φ ν) :
    AEMeasurable (coulombIntegrand φ) volume :=
  h.hole_integrable.aemeasurable.div (measurable_fst.sub measurable_snd).norm.aemeasurable

theorem Pauli.marginal_eq (h : Pauli φ ν) (x : Space) :
    (∫ y, hole φ (x,y)) = ∑ i, ν i * ‖φ i x‖ ^ 2 := by
  let q := fun (ij : Fin n × Fin n) (y : Space) =>
    (φ ij.2 x * star (φ ij.1 x)) * (φ ij.1 y * star (φ ij.2 y))
  have eq (y : Space) : (hole φ (x,y) : ℂ) = ∑ ij, q ij y := by
    simpa [q, channel, mul_comm] using hole_gram φ (fun _ => 1) (x,y)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun ij _ => (h.transition ij.1 ij.2).const_mul
    (φ ij.2 x * star (φ ij.1 x))), Fintype.sum_prod_type, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [q, integral_const_mul, h.gram]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]

theorem Pauli.marginal (h : Pauli φ ν) (x : Space) :
    (∫ y, hole φ (x,y)) ≤ density φ x := by
  rw [h.marginal_eq x]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (h.range i).2

theorem Pauli.sum_rule (h : Pauli φ (fun _ => 1)) (x : Space) :
    (∫ y, hole φ (x,y)) = density φ x := by
  simp [h.marginal_eq x, density]

end FormalChemResearch.PerdewSunFx
