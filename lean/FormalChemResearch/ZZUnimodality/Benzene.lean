module

public import FormalChemResearch.ZZUnimodality.Matching
public import FormalChemResearch.ZZUnimodality.Geometry
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open SimpleGraph Finset Polynomial Chemlib.Structure.SachsTheorem
open Chemlib.Structure.MatchingPolynomial
open scoped Classical

def singleCorner (a : Cell) (i : Fin 6) : ↥(vertices {a} \ vertices ∅) :=
  ⟨corner a i, by simp [vertices]⟩

def benzeneIso (a : Cell) : cycleGraph 6 ≃g residual {a} ∅ where
  toEquiv := Equiv.ofBijective (singleCorner a) (by
    constructor
    · intro i j he
      exact corner_injective a (congrArg Subtype.val he)
    · rintro ⟨v,hv⟩
      simp [vertices] at hv
      obtain ⟨i,hi⟩ := hv
      exact ⟨i,Subtype.ext hi⟩)
  map_rel_iff' := by
    intro i j
    change (SimpleGraph.fromEdgeSet (edges {a} : Set Edge)).Adj (corner a i) (corner a j) ↔ _
    rw [fromEdgeSet_adj]
    simp only [edges, singleton_biUnion, mem_coe, mem_image, mem_univ, true_and,
      side, Sym2.eq_iff, (corner_injective a).eq_iff, ne_eq]
    fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem two_matchings (a : Cell) : Nat.card (Dimers {a} ∅) = 2 := by
  unfold Dimers
  rw [← perfect_iso (benzeneIso a), ← perfect_count (m := 3) (by simp), matchingCount_eq_edge_sets]
  let E : Finset (Sym2 (Fin 6)) := {s(0,1),s(1,2),s(2,3),s(3,4),s(4,5),s(5,0)}
  have h : (cycleGraph 6).edgeFinset = E := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      rw [mem_edgeFinset, mem_edgeSet]
      fin_cases i <;> fin_cases j <;> decide +kernel
  rw [h]
  have he : ((E.powersetCard 3).filter fun (M : Finset (Sym2 (Fin 6))) =>
      (M : Set (Sym2 (Fin 6))).PairwiseDisjoint Sym2.toFinset) =
      (E.powersetCard 3).filter (fun M => ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint e.toFinset f.toFinset) := by
    ext M
    simp only [mem_filter]
    rfl
  rw [he]
  decide +kernel

theorem empty_matching (H : System) : Nat.card (Dimers H H) = 1 := by
  unfold Dimers
  rw [← perfect_count (m := 0) (by simp), matchingCount_eq_edge_sets]
  simp [Set.PairwiseDisjoint, filter_singleton]

theorem zzPoly_benzene (a : Cell) : zzPoly {a} = 2+X := by
  have hs : sextets {a} = {∅,{a}} := by
    ext s
    simp [sextets, Finset.subset_singleton_iff]
    exact fun h => by rcases h with rfl|rfl <;> simp
  rw [zzPoly, hs, sum_pair (by simp), two_matchings, empty_matching]
  simp

end FormalChemResearch.ZZ
