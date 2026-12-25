module

public import FormalChemResearch.ZZUnimodality.Flips

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset
open scoped Classical

variable {H S J : System} {v w : Vertex} {M : Dimers H S}

theorem Bond.as_flip (hh : Catacondensed H) (ht : TwoClasses H)
    (hs : S ∈ sextets H) (h : Bond M v w) : Flip (selected M) v w := by
  by_cases he : partner v = w
  · refine Or.inl ⟨?_,he⟩
    intro hv
    obtain ⟨a,ha,hv⟩ := vertex_mem.mp hv
    obtain ⟨ha,x,hx⟩ := mem_filter.mp ha
    exact (full_owner hh ht hs ha hx v hv).not_base h he
  · obtain ⟨a,ha,e⟩ := h.edge
    have ho : Own M a v := ⟨e.ends.1,Or.inr ⟨w,h,e,he⟩⟩
    exact Or.inr ⟨a,mem_filter.mpr ⟨ha,v,ho⟩,e,he⟩

theorem reconstruct (hh : Catacondensed H) (ht : TwoClasses H)
    (hs : S ∈ sextets H) (M : Dimers H S) :
    matchingOf ht (selected_valid hh ht hs M).1 (selected_valid hh ht hs M).2 = M := by
  apply Subtype.ext
  apply SimpleGraph.Subgraph.ext
  · exact M.property.2.verts_eq_univ.symm
  · funext x y
    apply propext
    change Flip (selected M) x.val y.val ↔ M.val.Adj x y
    constructor
    · intro hy
      obtain ⟨z,hz,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property x
      have he : Bond M x.val z.val := ⟨_,_,hz⟩
      have h : y = z := Subtype.ext (Flip.unique ht (selected_valid hh ht hs M).1
        hy (Bond.as_flip hh ht hs he))
      rwa [h]
    · exact fun hy => Bond.as_flip hh ht hs ⟨_,_,hy⟩

theorem selected_matchingOf (ht : TwoClasses H) (hj : J ∈ sextets H) (hs : S ⊆ J) :
    selected (matchingOf ht hj hs) = J := by
  have sub := mem_powerset.mp (mem_filter.mp hj).1
  ext a
  rw [selected,mem_filter]
  constructor
  · rintro ⟨ha,v,_,sa|⟨w,hb,he⟩⟩
    · exact hs sa
    obtain ⟨_,_,h⟩ := hb
    change Flip J v w at h
    rcases h with h|⟨b,hb,hb'⟩
    · exact (he.2 h.2).elim
    · exact (he.private_cell (ht a ha) (ht b (sub hb)) hb'.1).symm ▸ hb
  · intro ha
    have hv : corner a 0 ∈ vertices {a} := by simp [vertices]
    refine ⟨sub ha,corner a 0,hv,?_⟩
    by_cases h : a ∈ S
    · exact Or.inl h
    have hn : corner a 0 ∉ vertices S := by
      intro hm
      obtain ⟨b,hb,hb'⟩ := vertex_mem.mp hm
      exact h ((unique_face hj ha (hs hb) hv hb').symm ▸ hb)
    have hx : corner a 0 ∈ vertices H \ vertices S :=
      mem_sdiff.mpr ⟨vertex_mem.mpr ⟨a,sub ha,hv⟩,hn⟩
    obtain ⟨w,hw,_⟩ := other_unique (ht a (sub ha)) hv
    have hf : Flip J (corner a 0) w := Or.inr ⟨a,ha,hw⟩
    exact Or.inr ⟨w,⟨hx,(Flip.valid ht hj hs hx hf).1,hf⟩,hw⟩

def markedEquiv (hh : Catacondensed H) (ht : TwoClasses H) (hs : S ∈ sextets H) :
    Dimers H S ≃ ↥((sextets H).filter (fun J => S ⊆ J)) where
  toFun M := ⟨selected M,mem_filter.mpr (selected_valid hh ht hs M)⟩
  invFun j := matchingOf ht (mem_filter.mp j.property).1 (mem_filter.mp j.property).2
  left_inv M := reconstruct hh ht hs M
  right_inv _ := Subtype.ext (selected_matchingOf ht _ _)

theorem marked_card (hh : Catacondensed H) (ht : TwoClasses H) (hs : S ∈ sextets H) :
    Nat.card (Dimers H S) = ((sextets H).filter (fun J => S ⊆ J)).card := by
  rw [Nat.card_congr (markedEquiv hh ht hs), Nat.card_eq_fintype_card, Fintype.card_coe]

end FormalChemResearch.ZZ
