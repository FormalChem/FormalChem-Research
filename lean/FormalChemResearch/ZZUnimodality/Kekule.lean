module

public import FormalChemResearch.ZZUnimodality.Alternating
public import FormalChemResearch.ZZUnimodality.ClarCover

@[expose] public section
namespace FormalChemResearch.ZZ
open Finset

/-- The corner residues determine the alternating matching on the two
chosen cell classes. -/
def partner (v : Vertex) : Vertex :=
  if v.1%3 = 0 then
    if v.2%3 = 1 then (v.1+1,v.2-1) else (v.1+1,v.2)
  else if v.1%3 = 1 then
    if v.2%3 = 0 then (v.1-1,v.2+1) else (v.1-1,v.2)
  else if v.2%3 = 0 then (v.1,v.2+1) else (v.1,v.2-1)

set_option maxHeartbeats 1000000 in
theorem local_partner {a : Cell} (ha : residue a ≤ 1) (i : Fin 6) :
    ∃ j : Fin 6, (j = i+1 ∨ i = j+1) ∧
      partner (corner a i) = corner a j ∧ partner (corner a j) = corner a i := by
  have hc : (a.1 + 2*a.2)%3 = residue a := by unfold residue; omega
  have h : residue a = 0 ∨ residue a = 1 := by unfold residue at *; omega
  unfold residue at hc h
  rcases h with h|h <;> fin_cases i
  · refine ⟨1, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨0, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨3, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨2, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨5, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨4, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨5, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨2, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨1, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨4, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨3, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega
  · refine ⟨0, by decide, ?_⟩
    simp [partner,corner,dir,Prod.ext_iff]; split_ifs <;> omega

abbrev Carbon (H : System) := ↥(vertices H \ vertices ∅)

def alternatingMatching (H : System) : (residual H ∅).Subgraph where
  verts := Set.univ
  Adj v w := (residual H ∅).Adj v w ∧ partner v.val = w.val ∧ partner w.val = v.val
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩

theorem perfect_of_residues {H : System} (h : ∀ a ∈ H, residue a ≤ 1) :
    (alternatingMatching H).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  have hv := (mem_sdiff.mp v.property).1
  obtain ⟨a,ha,hv⟩ := mem_biUnion.mp hv
  obtain ⟨i,_,hi⟩ := mem_image.mp hv
  obtain ⟨j,hj,he,hf⟩ := local_partner (h a ha) i
  let w : Carbon H := ⟨corner a j,mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨a,ha,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩,by simp [vertices]⟩⟩
  rw [hi] at he hf
  refine ⟨w,⟨?_,he,hf⟩,fun y hy => Subtype.ext (hy.2.1.symm.trans he)⟩
  change (SimpleGraph.fromEdgeSet (edges H : Set Edge)).Adj v.val (corner a j)
  rw [SimpleGraph.fromEdgeSet_adj, ← hi]
  constructor
  · apply mem_biUnion.mpr
    refine ⟨a,ha,mem_image.mpr ?_⟩
    rcases hj with rfl|rfl
    · exact ⟨i,mem_univ _,rfl⟩
    · exact ⟨j,mem_univ _,Sym2.eq_swap⟩
  · intro heq
    have he' := corner_injective a heq
    subst j
    fin_cases i <;> revert hj <;> decide

theorem Comb.kekule (k : ℕ) : 0 < (zzPoly (Comb.comb k)).coeff 0 := by
  rw [zz_constant]
  let M : Dimers (Comb.comb k) ∅ := ⟨_, perfect_of_residues (Comb.residues k)⟩
  have : Nonempty (Dimers (Comb.comb k) ∅) := ⟨M⟩
  exact Nat.card_pos

end FormalChemResearch.ZZ
