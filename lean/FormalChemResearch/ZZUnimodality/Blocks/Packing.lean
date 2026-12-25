module

public import FormalChemResearch.ZZUnimodality.Ownership
public import FormalChemResearch.ZZUnimodality.DualTree
public import FormalChemResearch.ZZUnimodality.NoMixed
public import FormalChemResearch.ZZUnimodality.BlockGraph
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.Option
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ.Blocks
open Finset Polynomial
open scoped Classical

def corners (a : Cell) := univ.image (corner a)
def sides (a : Cell) := univ.image (side a)
abbrev footprint (M : Finset Edge) := M.biUnion Sym2.toFinset

/-- A finite packing is used only for cutting and gluing. Its dimer part is
transported to and from perfect matchings of the actual residual graph. -/
def PacksRegion (H S : System) (M : Finset Edge) (R : Finset Vertex) : Prop :=
  S ⊆ H ∧ M ⊆ edges H ∧ (S : Set Cell).PairwiseDisjoint corners ∧
  (M : Set Edge).PairwiseDisjoint Sym2.toFinset ∧ Disjoint (vertices S) (footprint M) ∧
  vertices S ∪ footprint M = R

def packed (H : System) :=
  (H.powerset ×ˢ (edges H).powerset).filter fun p => PacksRegion H p.1 p.2 (vertices H)

variable {H S : System} {M : Finset Edge} {x y : Vertex}

@[simp] theorem mem_packed :
    (S,M) ∈ packed H ↔ PacksRegion H S M (vertices H) := by
  simp only [packed,mem_filter,mem_product,mem_powerset]
  exact ⟨And.right, fun h => ⟨⟨h.1,h.2.1⟩,h⟩⟩

def flatten (m : Dimers H S) :=
  (edges H).filter fun e => ∃ v w, e = s(v,w) ∧ Bond m v w

theorem mem_flatten (m : Dimers H S) : s(x,y) ∈ flatten m ↔ Bond m x y := by
  rw [flatten,mem_filter]
  constructor
  · rintro ⟨_,v,w,e,h⟩
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact h.symm
  · exact fun h => ⟨edge_mem.mpr h.edge,_,_,rfl,h⟩

theorem incident {x : Vertex} {e : Edge} (h : x ∈ e.toFinset) :
    ∃ y, e = s(x,y) := Sym2.mem_iff_exists.mp (Sym2.mem_toFinset.mp h)

theorem flatten_valid (hs : S ∈ sextets H) (m : Dimers H S) :
    (S,flatten m) ∈ packed H := by
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hs
  have h : S ⊆ H := mem_powerset.mp hsub
  have he : footprint (flatten m) = vertices H \ vertices S := by
    ext v
    constructor
    · intro hv
      obtain ⟨e,hm,hv⟩ := mem_biUnion.mp hv
      obtain ⟨w,rfl⟩ := incident hv
      obtain ⟨hx,_,_⟩ := (mem_flatten m).mp hm
      exact hx
    · intro hv
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
      obtain ⟨w,hw⟩ := bond_exists m ha hb
      exact mem_biUnion.mpr ⟨_,(mem_flatten m).mpr hw,by simp⟩
  have hh : vertices S ⊆ vertices H := biUnion_subset_biUnion_of_subset_left _ h
  refine mem_packed.mpr ⟨h,filter_subset ..,?_,?_,by rw [he]; exact disjoint_sdiff,
    by rw [he,union_sdiff_of_subset hh]⟩
  · intro a ha b hb hn
    change Disjoint (corners a) (corners b)
    simpa only [vertices,singleton_biUnion,corners] using hdis ha hb hn
  · intro e ha f hb hn
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨w,rfl⟩ := incident hv
    obtain ⟨z,rfl⟩ := incident hw
    exact hn (congrArg (fun u => s(v,u)) (((mem_flatten m).mp ha).unique ((mem_flatten m).mp hb)))

theorem edge_valid (hp : (S,M) ∈ packed H) (h : s(x,y) ∈ M) :
    x ∈ vertices H \ vertices S ∧ x ≠ y := by
  obtain ⟨_,sub,_,_,hd,hu⟩ := mem_packed.mp hp
  have hx : x ∈ footprint M := mem_biUnion.mpr ⟨_,h,by simp⟩
  obtain ⟨a,_,ha⟩ := edge_mem.mp (sub h)
  exact ⟨mem_sdiff.mpr ⟨hu ▸ mem_union_right _ hx,fun he => disjoint_left.mp hd he hx⟩,
    ha.ends.2⟩

def toDimers (hp : (S,M) ∈ packed H) : Dimers H S :=
  let g : (residual H S).Subgraph := {
    verts := Set.univ
    Adj := fun u v => s(u.val,v.val) ∈ M
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ h => by rwa [Sym2.eq_swap]⟩
    adj_sub := fun {u v} h => by
      change (SimpleGraph.fromEdgeSet (edges H : Set Edge)).Adj u.val v.val
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨(mem_packed.mp hp).2.1 h,(edge_valid hp h).2⟩ }
  ⟨g,by
    rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
    intro v
    obtain ⟨_,_,_,hd,_,hu⟩ := mem_packed.mp hp
    obtain ⟨hv,hn⟩ := mem_sdiff.mp v.property
    have hu' : v.val ∈ vertices S ∪ footprint M := (congrArg (fun R => v.val ∈ R) hu).mpr hv
    obtain ⟨e,he,hv⟩ := mem_biUnion.mp ((mem_union.mp hu').resolve_left hn)
    obtain ⟨w,rfl⟩ := incident hv
    have hw : s(w,v.val) ∈ M := by rwa [Sym2.eq_swap]
    refine ⟨⟨w,(edge_valid hp hw).1⟩,he,fun y hy => Subtype.ext ?_⟩
    apply Sym2.congr_right.mp
    by_contra h
    exact disjoint_left.mp (hd hy he h) (by simp : v.val ∈ s(v.val,y.val).toFinset) hv⟩

theorem edge_fiber (hs : S ∈ sextets H) :
    Nat.card (Dimers H S) = ((edges H).powerset.filter fun M => (S,M) ∈ packed H).card := by
  let T := (edges H).powerset.filter fun M => (S,M) ∈ packed H
  let e : Dimers H S ≃ ↥T := {
    toFun m := ⟨flatten m,mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),flatten_valid hs m⟩⟩
    invFun y := toDimers (mem_filter.mp y.property).2
    left_inv m := by
      apply Subtype.ext
      apply SimpleGraph.Subgraph.ext m.property.2.verts_eq_univ.symm
      funext x y
      apply propext
      change s(x.val,y.val) ∈ flatten m ↔ _
      rw [mem_flatten]
      exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨_,_,h⟩⟩
    right_inv y := by
      apply Subtype.ext
      ext e
      induction e using Sym2.ind with
      | _ v w =>
        have hp := (mem_filter.mp y.property).2
        change s(v,w) ∈ flatten (toDimers hp) ↔ s(v,w) ∈ y.val
        rw [mem_flatten]
        exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨(edge_valid hp h).1,
          (edge_valid hp (show s(w,v) ∈ y.val by rwa [Sym2.eq_swap])).1,h⟩⟩ }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem zz_packed (H : System) : zzPoly H = ∑ q ∈ packed H, X ^ q.1.card := by
  have e : packed H = ((sextets H) ×ˢ (edges H).powerset).filter fun q => q ∈ packed H := by
    ext ⟨S,M⟩
    rw [mem_filter,mem_product]
    refine (and_iff_right_of_imp ?_).symm
    intro h
    obtain ⟨hs,hm,hd,_⟩ := mem_packed.mp h
    exact ⟨mem_filter.mpr ⟨mem_powerset.mpr hs,by
      intro a ha b hb hn
      simpa only [vertices,singleton_biUnion,corners] using! (show Disjoint (corners a) (corners b) from hd ha hb hn)⟩,mem_powerset.mpr hm⟩
  rw [e,sum_filter,sum_product]
  apply Finset.sum_congr rfl
  intro S hs
  rw [edge_fiber hs,← sum_filter]
  dsimp only
  rw [sum_const,nsmul_eq_mul]
  simp

end FormalChemResearch.ZZ.Blocks
