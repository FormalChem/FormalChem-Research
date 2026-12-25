/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: unique constructability is equivalent to dominance for every finite
directed graph.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Finite

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel

open Finset AllNSI1
variable {N : ℕ} {G : Fin N → Fin N → Prop} {σ : TreeFamily G}

abbrev parentsOf (σ : TreeFamily G) (r : Fin N) := (σ r).parent

theorem parents_valid (σ : TreeFamily G) : Family G (parentsOf σ) :=
  fun r => ⟨⟨(σ r).root_fixed, fun x => ⟨N, (σ r).reaches_root x⟩⟩, (σ r).valid_edge⟩

theorem parents_tree (σ : TreeFamily G) : RowsTree (parentsOf σ) :=
  fun r => (parents_valid σ r).1

abbrev CyclicSwapFree (G : Fin N → Fin N → Prop) (σ : TreeFamily G) :=
  CSF (parentsOf σ)

abbrev Prefers (σ : TreeFamily G) := AllNSI1.Prefers (parentsOf σ)

abbrev EdmondsModule (σ : TreeFamily G) := AllNSI1.EdmondsModule (parentsOf σ)

def supportArcs (σ : TreeFamily G) : Finset (Fin N × Fin N) :=
  univ.filter fun e => 0 < edgeMultiset σ e

@[simp] theorem mem_supportArcs {e : Fin N × Fin N} :
    e ∈ supportArcs σ ↔ 0 < edgeMultiset σ e := by simp [supportArcs]

theorem supportArcs_eq (σ : TreeFamily G) : supportArcs σ = support (parentsOf σ) := by
  ext ⟨x,y⟩
  simp [edgeMultiset, card_pos, Finset.Nonempty, RootedTree.usesEdge, Arc, parentsOf]

theorem unique_implies_csf (hu : IsUniquelyConstructable G σ) : CyclicSwapFree G σ := by
  apply unique_csf (parents_valid σ)
  intro P hp he
  let τ : TreeFamily G := fun r =>
    ⟨P r, (hp r).1.fixed, (hp r).2, fun v =>
      iterate_eq_fixed_of_exists (hp r).1.fixed ((hp r).1.path v)⟩
  exact congrArg parentsOf (hu τ he)

theorem csf_pref_acyclic (hc : CyclicSwapFree G σ) (x : Fin N) : Acyclic (Prefers σ x) :=
  AllNSI1.csf_pref_acyclic (parents_tree σ) hc x

theorem pref_acyclic_exists_edmondsModule (h : ∀ x, Acyclic (Prefers σ x)) (hn : 2 ≤ N) :
    ∃ C : AllNSI1.Cycle (Fin N), EdmondsModule σ C :=
  AllNSI1.pref_acyclic_exists_edmondsModule (parents_tree σ) h (by simpa using hn)

theorem csf_integerDominates (hc : CyclicSwapFree G σ) : ∃ L, IntegerDominates σ L := by
  obtain ⟨L,hw⟩ := (csf_induction (parents_tree σ) hc).1
  have eq {r : Fin N} (T : RootedTree G r) :
      total L T.parent = ∑ v ∈ univ.erase r, L v (T.parent v) := by
    rw [total, ← add_sum_erase _ _ (mem_univ r), T.root_fixed, hw.1, zero_add]
  refine ⟨L,fun r T ht => ?_⟩
  rw [← eq, ← eq]
  exact Int.add_one_le_of_lt (hw.2 r T.parent
    ⟨T.root_fixed,fun x => ⟨N,T.reaches_root x⟩⟩ (fun he => ht (RootedTree.ext he)))

theorem csf_implies_dominant (hc : CyclicSwapFree G σ) : IsDominant G σ := by
  obtain ⟨_,hw⟩ := csf_integerDominates hc
  exact hw.isDominant

/-- Every finite directed graph satisfies SI-1: `all_N_si1 G σ` has type `IsUniquelyConstructable G σ ↔ IsDominant G σ`. -/
theorem all_N_si1 (G : Fin N → Fin N → Prop) (σ : TreeFamily G) :
    IsUniquelyConstructable G σ ↔ IsDominant G σ :=
  ⟨fun h => csf_implies_dominant (unique_implies_csf h), IsDominant.isUniquelyConstructable⟩

theorem all_N_unique_iff_csf (G : Fin N → Fin N → Prop) (σ : TreeFamily G) :
    IsUniquelyConstructable G σ ↔ CyclicSwapFree G σ :=
  ⟨unique_implies_csf, fun h => (csf_implies_dominant h).isUniquelyConstructable⟩

theorem all_N_dominant_iff_csf (G : Fin N → Fin N → Prop) (σ : TreeFamily G) :
    IsDominant G σ ↔ CyclicSwapFree G σ :=
  (all_N_si1 G σ).symm.trans (all_N_unique_iff_csf G σ)

theorem all_N_support_card_le (hu : IsUniquelyConstructable G σ) :
    (supportArcs σ).card ≤ 2 * N - 2 := by
  rw [supportArcs_eq]
  simpa using (csf_induction (parents_tree σ) (unique_implies_csf hu)).2

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel
