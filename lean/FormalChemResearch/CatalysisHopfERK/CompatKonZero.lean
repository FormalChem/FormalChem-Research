module

public import FormalChemResearch.CatalysisHopfERK.Network

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

theorem compatKonZero (x c : State) (h : totals x = totals c) :
    x - c ∈ erkKonZeroNet.stoichSubspace := by
  let v := x - c
  have col (r : Fin 17) : erkKonZeroNet.rxnVec r ∈ erkKonZeroNet.stoichSubspace :=
    Submodule.subset_span ⟨r, rfl⟩
  have expansion : v =
      (v 10 + v 11 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9) • erkKonZeroNet.rxnVec 0 +
      (v 11 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9) • erkKonZeroNet.rxnVec 2 +
      (v 11 + v 3 + v 4 + v 7 + v 9) • erkKonZeroNet.rxnVec 3 +
      (v 5 + v 8) • erkKonZeroNet.rxnVec 4 +
      (v 3 + v 4 + v 7 + v 9) • erkKonZeroNet.rxnVec 5 +
      (v 4 + v 7 + v 9) • erkKonZeroNet.rxnVec 7 +
      (-v 7 - v 9) • erkKonZeroNet.rxnVec 9 +
      (-v 7) • erkKonZeroNet.rxnVec 11 +
      (v 5) • erkKonZeroNet.rxnVec 14 := by
    simp only [totals, Prod.mk.injEq] at h
    obtain ⟨hs, he, hf⟩ := h
    funext i
    fin_cases i <;> norm_num [v, erkKonZeroNet, ReactionNetwork.rxnVec, complexes] <;> linarith
  change v ∈ _
  rw [expansion]
  repeat' first | apply Submodule.add_mem | exact Submodule.smul_mem _ _ (col _)

end CatalysisHopfERK.ERK
