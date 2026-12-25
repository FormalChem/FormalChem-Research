module

public import FormalChemResearch.FancherHorowitz.Defs

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Matrix Chemlib.Foundations.MatrixTree
open FormalChem.Foundations.BirkhoffVonNeumann

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Add holding flux to complete a balanced rate matrix to equal margins.
Holding flux has zero contribution to every adjoint energy. -/
theorem permutation_flux (q : Matrix V V ℝ) (hp : ∀ i j, 0 ≤ q i j)
    (hb : ∀ i, ∑ j, q i j = ∑ j, q j i) :
    ∃ w : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧
      ∀ i j, i ≠ j → q i j = ∑ σ, w σ * σ.permMatrix ℝ i j := by
  let s := ∑ i, ∑ j, q i j
  let M := q + diagonal fun i => s - ∑ j, q i j
  have hs : 0 ≤ s := sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j
  have hm : HasMargins M s := by
    refine ⟨fun i j => add_nonneg (hp i j) ?_, fun i => ?_, fun j => ?_⟩
    · rw [diagonal_apply]
      split
      · exact sub_nonneg.mpr (single_le_sum
          (fun i _ => sum_nonneg fun j _ => hp i j) (mem_univ i))
      exact le_rfl
    · simp [M, sum_add_distrib, diagonal_apply]
    · simp [M, sum_add_distrib, diagonal_apply, hb j]
  obtain ⟨w, hw, _, he⟩ := scaledPermutationDecomposition M s hs hm
  refine ⟨w, hw, fun i j hij => ?_⟩
  simpa [M, Matrix.sum_apply, diagonal_apply, hij] using
    congrArg (fun A : Matrix V V ℝ => A i j) he.symm

theorem permutation_energy (q : Matrix V V ℝ) (hp : ∀ i j, 0 ≤ q i j)
    (hb : ∀ i, ∑ j, q i j = ∑ j, q j i) (v g : V → ℝ) (d : Matrix V V ℝ)
    (h : ∀ σ : Equiv.Perm V, 0 ≤ ∑ i, ∑ j,
      σ.permMatrix ℝ i j * ((v i - v j) * (g i + d i j))) :
    0 ≤ ∑ i, ∑ j, q i j * ((v i - v j) * (g i + d i j)) := by
  obtain ⟨w, hw, he⟩ := permutation_flux q hp hb
  have hx := sum_nonneg (s := univ) (fun σ _ => mul_nonneg (hw σ) (h σ))
  simp only [mul_sum, ← mul_assoc] at hx
  rw [sum_comm] at hx
  refine hx.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  rw [he i j hij, sum_mul]
  simp only [mul_assoc]

end FormalChemResearch.FancherHorowitz
