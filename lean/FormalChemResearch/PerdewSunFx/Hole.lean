module

public import FormalChemResearch.PerdewSunFx.Model

public section

namespace FormalChemResearch.PerdewSunFx

open FormalChem.QuantumChemistry.VirialTheorem (Space)
open FormalChem.QuantumChemistry.CoordinateScaling
open MeasureTheory
open scoped ComplexConjugate

noncomputable section

variable {n : ℕ} (φ : Fin n → Space → ℂ)

@[expose] def hole (p : Space × Space) : ℝ := ‖exchangeKernel φ p.1 p.2‖ ^ 2

theorem hole_swap (p : Space × Space) : hole φ p.swap = hole φ p := by
  have h : exchangeKernel φ p.2 p.1 = star (exchangeKernel φ p.1 p.2) := by
    simp [exchangeKernel, mul_comm]
  simp [hole, h]

theorem hole_le (p : Space × Space) : hole φ p ≤ density φ p.1 * density φ p.2 := by
  unfold hole exchangeKernel
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, norm_star]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

@[expose] def channel (g : Space → ℂ) (ij : Fin n × Fin n) (x : Space) : ℂ :=
  φ ij.2 x * star (φ ij.1 x) * g x

theorem hole_gram (g : Space → ℂ) (p : Space × Space) :
    (hole φ p : ℂ) * g p.1 * star (g p.2) =
      ∑ ij, channel φ g ij p.1 * star (channel φ g ij p.2) := by
  rw [hole, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Fintype.sum_prod_type]
  simp only [exchangeKernel, map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [channel, star_mul, Complex.star_def, map_mul, starRingEnd_self_apply]
  ring

theorem hole_quadratic (g : Space → ℂ) (hg : ∀ ij, Integrable (channel φ g ij)) :
    (∫ p : Space × Space, (hole φ p : ℂ) * g p.1 * star (g p.2)) =
      ∑ ij, ((‖∫ x, channel φ g ij x‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [hole_gram]
  rw [Measure.volume_eq_prod, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro ij _
    rw [integral_prod_mul (channel φ g ij) (fun x => star (channel φ g ij x))]
    simp [integral_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro ij _
    exact (hg ij).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg ij))

theorem schur_positivity (g : Space → ℂ) (hg : ∀ ij, Integrable (channel φ g ij)) :
    0 ≤ (∫ p : Space × Space, (hole φ p : ℂ) * g p.1 * star (g p.2)).re := by
  rw [hole_quadratic φ g hg, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ => by rw [Complex.ofReal_re]; exact sq_nonneg _

end
end FormalChemResearch.PerdewSunFx
