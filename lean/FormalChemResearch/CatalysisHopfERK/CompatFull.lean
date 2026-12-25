module

public import FormalChemResearch.CatalysisHopfERK.Network

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

theorem compatFull (x c : State) (h : totals x = totals c) :
    x - c ∈ erkFullNet.stoichSubspace := by
  let v := x - c
  have col (r : Fin 18) : erkFullNet.rxnVec r ∈ erkFullNet.stoichSubspace :=
    Submodule.subset_span ⟨r, rfl⟩
  have expansion : v =
      (v 10 + v 11 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9) • erkFullNet.rxnVec 0 +
      (v 11 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + v 9) • erkFullNet.rxnVec 2 +
      (v 11 + v 3 + v 4 + v 7 + v 9) • erkFullNet.rxnVec 3 +
      (v 5 + v 8) • erkFullNet.rxnVec 5 +
      (v 3 + v 4 + v 7 + v 9) • erkFullNet.rxnVec 6 +
      (v 4 + v 7 + v 9) • erkFullNet.rxnVec 8 +
      (-v 7 - v 9) • erkFullNet.rxnVec 10 +
      (-v 7) • erkFullNet.rxnVec 12 +
      (v 5) • erkFullNet.rxnVec 15 := by
    simp only [totals, Prod.mk.injEq] at h
    obtain ⟨hs, he, hf⟩ := h
    funext i
    fin_cases i <;> norm_num [v, erkFullNet, ReactionNetwork.rxnVec, complexes] <;> linarith
  change v ∈ _
  rw [expansion]
  repeat' first | apply Submodule.add_mem | exact Submodule.smul_mem _ _ (col _)

end CatalysisHopfERK.ERK
