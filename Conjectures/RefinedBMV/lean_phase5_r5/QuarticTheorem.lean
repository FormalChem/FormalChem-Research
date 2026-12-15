import StrictAlgebra
import SingularClosure
import SpecDefeq

namespace RefinedBMV.Phase5R5
open Matrix Phase5R3
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section

theorem hermitian_of_paths {n : ℕ} (h : Paths4 n) (A B : Mat 3)
    (hA : A.PosSemidef) (hB : B.IsHermitian) : 0 ≤ defect n 4 A B := by
  let U := star hA.1.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hD : e A = diagonal (Complex.ofReal ∘ hA.1.eigenvalues) :=
    hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have hB' : (e B).IsHermitian := by
    change star (e B) = e B
    rw [← map_star, show star B = B from hB.eq]
  have hp := h hA.1.eigenvalues (e B) hA.eigenvalues_nonneg hB'
  change 0 ≤ ∑ p : Fin 4 → Fin 3, (RefinedBMV.pathWeight (e B) p).re *
    RefinedBMV.deltaKernel n 4 (hA.1.eigenvalues ∘ p) at hp
  rw [← path_expansion_re n 4 (by decide) _ hA.eigenvalues_nonneg, ← hD] at hp
  rw [show wordAvg n 4 (e A) (e B) = wordAvg n 4 A B from wordAvg_unitary n 4 A B U,
      evenTrace_unitary n 4 A B hA U] at hp
  exact hp

theorem quartic_of_rows {n : ℕ} (hn : 1 ≤ n) (rows : SortedRows n) : E4 n :=
  singular_closure hn (fun A B ha hb =>
    hermitian_of_paths (paths_of_strict (strict_of_rows hn rows)) A B ha.posSemidef hb)

theorem conjectureE_of_rows {n : ℕ} (hn : 1 ≤ n) (rows : SortedRows n) :
    RefinedBMV.ConjectureE 3 n 4 := by
  intro A B hA hB
  simpa using! quartic_of_rows hn rows A B hA hB.isHermitian

theorem conjectureL_of_rows {n : ℕ} (hn : 1 ≤ n) (rows : SortedRows n) :
    RefinedBMV.ConjectureL 3 n 4 :=
  conjectureE_implies_conjectureL (by decide) (conjectureE_of_rows hn rows)

end
end RefinedBMV.Phase5R5
