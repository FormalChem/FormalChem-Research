module

public import FormalChemResearch.ZZUnimodality.ClarCover

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Chemlib.Structure.SachsTheorem Chemlib.Structure.MatchingPolynomial
open FormalChem.Structure.HosoyaIndex
open Polynomial Finset
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {D : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel D.Adj]

theorem perfect_iso (e : G ≃g D) :
    Nat.card {M : G.Subgraph // M.IsPerfectMatching} =
      Nat.card {M : D.Subgraph // M.IsPerfectMatching} := by
  rw [perfect_matching_count, perfect_matching_count]
  apply Finset.card_equiv e.toEquiv.permCongr
  intro σ
  simp only [mem_filter, mem_univ, true_and]
  apply and_congr
  · rw [← e.toEquiv.forall_congr_right]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    exact forall_congr' fun _ => e.map_rel_iff.symm
  · rw [← e.toEquiv.forall_congr_right]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, e.toEquiv.injective.eq_iff]

theorem perfect_count {m : ℕ} (hm : Fintype.card V = 2*m) :
    matchingCount G m = Nat.card {M : G.Subgraph // M.IsPerfectMatching} := by
  rw [matchingCount, ← hm, ← card_univ, powersetCard_self, sum_singleton]
  let e : G.induce (↑(univ : Finset V) : Set V) ≃g G :=
    ⟨⟨Subtype.val,fun x => ⟨x,mem_univ _⟩,fun _ => rfl,fun _ => rfl⟩, Iff.rfl⟩
  rw [← perfect_iso e, ← Nat.card_congr (perfectMatchingEquiv _)]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem matching_generating_coeff {m : ℕ} (hm : 2*m ≤ Fintype.card V) :
    (matchingGeneratingPoly G).coeff m = matchingCount G m := by
  rw [matchingGeneratingPoly, finsetSum_coeff, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hk)]

theorem dimers_coeff (H S : System) {m : ℕ}
    (hm : Fintype.card ↥(vertices H \ vertices S) = 2*m) :
    (matchingGeneratingPoly (residual H S)).coeff m = Nat.card (Dimers H S) ∧
    (matchingPoly (residual H S)).coeff 0 = (-1 : ℝ)^m * Nat.card (Dimers H S) := by
  have h := matchingPoly_coeff_even (residual H S) m hm.ge
  rw [hm, Nat.sub_self, perfect_count hm] at h
  exact ⟨(matching_generating_coeff hm.ge).trans (perfect_count hm),h⟩

end FormalChemResearch.ZZ
