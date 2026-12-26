module

public import FormalChemResearch.ZZUnimodality.LocalEdges

@[expose] public section
namespace FormalChemResearch.ZZ
open Finset
variable {H S : System} {a b : Cell} {v w x : Vertex}

def Bond (M : Dimers H S) (v w : Vertex) : Prop :=
  ∃ hv hw, M.val.Adj ⟨v,hv⟩ ⟨w,hw⟩

def Own (M : Dimers H S) (a : Cell) (v : Vertex) : Prop :=
  v ∈ vertices {a} ∧ (a ∈ S ∨ ∃ w, Bond M v w ∧ Other a v w)

def Mixed (M : Dimers H S) (a : Cell) : Prop :=
  ∃ v w, Own M a v ∧ w ∈ vertices {a} ∧ ¬Own M a w

variable {M : Dimers H S}

theorem Bond.symm (h : Bond M v w) : Bond M w v := by
  obtain ⟨hv,hw,he⟩ := h
  exact ⟨hw,hv,he.symm⟩

theorem Bond.unique (h : Bond M v w) (g : Bond M v x) : w = x := by
  obtain ⟨_,_,he⟩ := h
  obtain ⟨_,_,hf⟩ := g
  exact congrArg Subtype.val (M.property.1.eq_of_adj_left he hf)

theorem Bond.out (h : Bond M v w) : v ∉ vertices S := by
  obtain ⟨hv,_,_⟩ := h
  exact (mem_sdiff.mp hv).2

theorem Bond.edge (h : Bond M v w) : ∃ a ∈ H, RingEdge a v w := by
  obtain ⟨hv,hw,he⟩ := h
  have h' : (SimpleGraph.fromEdgeSet (edges H : Set Edge)).Adj v w := M.val.adj_sub he
  rw [SimpleGraph.fromEdgeSet_adj] at h'
  exact edge_mem.mp h'.1

theorem bond_exists (M : Dimers H S) (hv : v ∈ vertices H) (hs : v ∉ vertices S) :
    ∃ w, Bond M v w := by
  obtain ⟨w,hw,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property
    ⟨v,mem_sdiff.mpr ⟨hv,hs⟩⟩
  exact ⟨w.val,_,_,hw⟩

theorem Own.unique (ht : TwoClasses H) (hs : S ∈ sextets H)
    (ha : a ∈ H) (hb : b ∈ H) (h : Own M a v) (g : Own M b v) : a = b := by
  rcases h.2 with sa|⟨y,hy,ey⟩ <;> rcases g.2 with sb|⟨z,hz,ez⟩
  · by_contra hn
    exact disjoint_left.mp ((mem_filter.mp hs).2 sa sb hn) h.1 g.1
  · exact (hz.out (vertex_mem.mpr ⟨a,sa,h.1⟩)).elim
  · exact (hy.out (vertex_mem.mpr ⟨b,sb,g.1⟩)).elim
  · have e := hy.unique hz
    subst z
    exact ey.private_cell (ht a ha) (ht b hb) ez.1

theorem Own.not_base (h : Own M a v) (he : Bond M v w) : partner v ≠ w := by
  rcases h.2 with ha|⟨y,hy,ey⟩
  · exact (he.out (vertex_mem.mpr ⟨a,ha,h.1⟩)).elim
  · rw [← hy.unique he]; exact ey.2

theorem Own.across (ha : residue a ≤ 1) (h : Own M a v) (he : Other a v w) :
    Own M a w := by
  refine ⟨he.1.symm.ends.1,?_⟩
  rcases h.2 with hs|⟨y,hy,ey⟩
  · exact Or.inl hs
  · have e := (other_unique ha h.1).unique ey he
    subst y
    exact Or.inr ⟨_,hy.symm,he.symm ha⟩

theorem split_neighbor (ht : TwoClasses H) (hs : S ∈ sextets H)
    (ha : a ∈ H) (e : RingEdge a v w) (h : Own M a v) (hn : ¬Own M a w) :
    ∃ b ∈ H, b ≠ a ∧ Mixed M b ∧ RingEdge b v w := by
  have hp : partner v = w := by
    by_contra ne
    exact hn (Own.across (ht a ha) h ⟨e,ne⟩)
  have hp' : partner w = v := hp ▸ (base_edge (ht a ha) h.1).2
  have ho : ∃ b ∈ H, Own M b w := by
    by_cases hw : w ∈ vertices S
    · obtain ⟨b,hb,hv⟩ := vertex_mem.mp hw
      exact ⟨b,mem_powerset.mp (mem_filter.mp hs).1 hb,hv,Or.inl hb⟩
    · obtain ⟨y,hy⟩ := bond_exists M (vertex_mem.mpr ⟨a,ha,e.symm.ends.1⟩) hw
      obtain ⟨b,hb,eb⟩ := hy.edge
      refine ⟨b,hb,eb.ends.1,Or.inr ⟨y,hy,eb,?_⟩⟩
      rw [hp']
      rintro rfl
      exact h.not_base hy.symm hp
  obtain ⟨b,hb,hb'⟩ := ho
  have ne : b ≠ a := by rintro rfl; contradiction
  refine ⟨b,hb,ne,?_,?_⟩
  · have hv := (base_edge (ht b hb) hb'.1).1.symm.ends.1
    rw [hp'] at hv
    exact ⟨w,v,hb',hv,fun h' => ne (Own.unique ht hs hb ha h' h)⟩
  · rw [← hp']
    exact (base_edge (ht b hb) hb'.1).1.symm

end FormalChemResearch.ZZ
