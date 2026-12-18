import QuarticTheorem
import SourceVerified
import CertifiedRows

namespace RefinedBMV.Phase5R5
open Phase5R3
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem sorted_rows (n : ℕ) (hn : 1 ≤ n) : SortedRows n :=
  sorted_of_source hn (source_identity n) certified_rows

theorem quartic_d3_all_n_hermitian :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A B : Mat 3), A.PosSemidef → B.IsHermitian →
      (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re :=
  fun n hn => quartic_of_rows hn (sorted_rows n hn)

theorem conjectureE_d3_all_n_quartic :
    ∀ (n : ℕ), 1 ≤ n → RefinedBMV.ConjectureE 3 n 4 :=
  fun n hn => conjectureE_of_rows hn (sorted_rows n hn)

theorem conjectureL_d3_all_n_quartic :
    ∀ (n : ℕ), 1 ≤ n → RefinedBMV.ConjectureL 3 n 4 :=
  fun n hn => conjectureL_of_rows hn (sorted_rows n hn)

theorem conjectureL_d3_all_m_quartic :
    ∀ (m : ℕ), 1 ≤ m → RefinedBMV.ConjectureL 3 4 m :=
  fun m hm => RefinedBMV.conjectureL_symm (conjectureL_d3_all_n_quartic m hm)

theorem quartic_d3_continuum_hermitian :
    ∀ (H B : Mat 3), H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B :=
  continuum_of_finite quartic_d3_all_n_hermitian

theorem target_r5_d3_quartic :
    (∀ H B : Mat 3, H.IsHermitian → B.IsHermitian → 0 ≤ continuousDefect 4 H B) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∀ A B : Mat 3, A.PosSemidef → B.IsHermitian →
        (((A ^ ((n : ℝ) / 4) * B) ^ 4).trace).re ≤ (RefinedBMV.wordAvg n 4 A B).re) ∧
      RefinedBMV.ConjectureE 3 n 4 ∧ RefinedBMV.ConjectureL 3 n 4 :=
  ⟨quartic_d3_continuum_hermitian, fun n hn =>
    ⟨quartic_d3_all_n_hermitian n hn, conjectureE_d3_all_n_quartic n hn,
     conjectureL_d3_all_n_quartic n hn⟩⟩

end RefinedBMV.Phase5R5
