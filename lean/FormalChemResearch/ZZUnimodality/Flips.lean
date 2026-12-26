module

public import FormalChemResearch.ZZUnimodality.NoMixed

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Finset
open scoped Classical

variable {H S J : System} {v w : Vertex} {a b : Cell}

def selected (M : Dimers H S) := H.filter fun a => ∃ v, Own M a v

theorem selected_valid (hh : Catacondensed H) (ht : TwoClasses H)
    (hs : S ∈ sextets H) (M : Dimers H S) : selected M ∈ sextets H ∧ S ⊆ selected M := by
  have hsub := mem_powerset.mp (mem_filter.mp hs).1
  constructor
  · refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),?_⟩
    intro a ha b hb hn
    obtain ⟨ha',v,hv⟩ := mem_filter.mp ha
    obtain ⟨hb',w,hw⟩ := mem_filter.mp hb
    refine disjoint_left.mpr fun x hx hy => hn ?_
    exact Own.unique ht hs ha' hb' (full_owner hh ht hs ha' hv x hx)
      (full_owner hh ht hs hb' hw x hy)
  · intro a ha
    exact mem_filter.mpr ⟨hsub ha,corner a 0,by simp [vertices],Or.inl ha⟩

theorem unique_face (hj : J ∈ sextets H) (ha : a ∈ J) (hb : b ∈ J)
    (hv : v ∈ vertices {a}) (hw : v ∈ vertices {b}) : a = b := by
  by_contra hn
  exact disjoint_left.mp ((mem_filter.mp hj).2 ha hb hn) hv hw

theorem vertex_mono (h : S ⊆ H) : vertices S ⊆ vertices H := by
  intro x hx
  obtain ⟨a,ha,hv⟩ := vertex_mem.mp hx
  exact vertex_mem.mpr ⟨a,h ha,hv⟩

def Flip (J : System) (v w : Vertex) : Prop :=
  (v ∉ vertices J ∧ partner v = w) ∨ ∃ a ∈ J, Other a v w

theorem Flip.unique (ht : TwoClasses H) (hj : J ∈ sextets H)
    {x : Vertex} (h : Flip J v w) (g : Flip J v x) : w = x := by
  rcases h with ⟨hv,he⟩|⟨a,ha,he⟩ <;> rcases g with ⟨hv',he'⟩|⟨b,hb,he'⟩
  · exact he.symm.trans he'
  · exact (hv (vertex_mem.mpr ⟨b,hb,he'.1.ends.1⟩)).elim
  · exact (hv' (vertex_mem.mpr ⟨a,ha,he.1.ends.1⟩)).elim
  · have heq := unique_face hj ha hb he.1.ends.1 he'.1.ends.1
    subst b
    exact (other_unique (ht a (mem_powerset.mp (mem_filter.mp hj).1 ha)) he.1.ends.1).unique he he'

theorem flip_exists (ht : TwoClasses H) (hj : J ∈ sextets H)
    : ∃ w, Flip J v w := by
  by_cases hx : v ∈ vertices J
  · obtain ⟨a,ha,hv⟩ := vertex_mem.mp hx
    obtain ⟨w,hw,_⟩ := other_unique (ht a (mem_powerset.mp (mem_filter.mp hj).1 ha)) hv
    exact ⟨w,Or.inr ⟨a,ha,hw⟩⟩
  · exact ⟨_,Or.inl ⟨hx,rfl⟩⟩

theorem Flip.valid (ht : TwoClasses H) (hj : J ∈ sextets H) (hs : S ⊆ J)
    (hv : v ∈ vertices H \ vertices S) (h : Flip J v w) :
    w ∈ vertices H \ vertices S ∧ Flip J w v ∧
      (SimpleGraph.fromEdgeSet (edges H : Set Edge)).Adj v w := by
  have hsub := mem_powerset.mp (mem_filter.mp hj).1
  obtain ⟨hv,hout⟩ := mem_sdiff.mp hv
  rw [SimpleGraph.fromEdgeSet_adj]
  rcases h with ⟨hnot,rfl⟩|⟨a,ha,he⟩
  · obtain ⟨a,ha,hv⟩ := vertex_mem.mp hv
    obtain ⟨he,hi⟩ := base_edge (ht a ha) hv
    have hn : partner v ∉ vertices J := by
      intro h
      obtain ⟨b,hb,hb'⟩ := vertex_mem.mp h
      have h' := (base_edge (ht b (hsub hb)) hb').1.symm.ends.1
      rw [hi] at h'
      exact hnot (vertex_mem.mpr ⟨b,hb,h'⟩)
    exact ⟨mem_sdiff.mpr ⟨vertex_mem.mpr ⟨a,ha,he.symm.ends.1⟩,fun h => hn (vertex_mono hs h)⟩,
      Or.inl ⟨hn,hi⟩,edge_mem.mpr ⟨a,ha,he⟩,he.ends.2⟩
  · have hn : w ∉ vertices S := by
      intro h
      obtain ⟨b,hb,hb'⟩ := vertex_mem.mp h
      have h' := unique_face hj ha (hs hb) he.1.symm.ends.1 hb'
      subst b
      exact hout (vertex_mem.mpr ⟨a,hb,he.1.ends.1⟩)
    exact ⟨mem_sdiff.mpr ⟨vertex_mem.mpr ⟨a,hsub ha,he.1.symm.ends.1⟩,hn⟩,
      Or.inr ⟨a,ha,he.symm (ht a (hsub ha))⟩,edge_mem.mpr ⟨a,hsub ha,he.1⟩,he.1.ends.2⟩

def matchingOf (ht : TwoClasses H) (hj : J ∈ sextets H) (hs : S ⊆ J) : Dimers H S :=
  let D : (residual H S).Subgraph := {
    verts := Set.univ
    Adj := fun x y => Flip J x.val y.val
    adj_sub := fun {x _} h => (Flip.valid ht hj hs x.property h).2.2
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun x _ h => (Flip.valid ht hj hs x.property h).2.1⟩ }
  ⟨D,by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro x
    obtain ⟨y,hy⟩ := flip_exists (v := x.val) ht hj
    exact ⟨⟨y,(Flip.valid ht hj hs x.property hy).1⟩,hy,
      fun _ h => Subtype.ext (Flip.unique ht hj h hy)⟩⟩

end FormalChemResearch.ZZ
