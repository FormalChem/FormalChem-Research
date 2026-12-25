module

public import FormalChemResearch.ZZUnimodality.Blocks.Growth

@[expose] public section
namespace FormalChemResearch.ZZ
open Blocks

theorem Catacondensed.no_three_at_vertex {H : System} (h : Catacondensed H)
    {a b c : Cell} {v : Vertex} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (va : v ∈ corners a) (vb : v ∈ corners b) (vc : v ∈ corners c) : False := by
  have e := adj_of_common_vertex ab va vb
  have f := adj_of_common_vertex bc vb vc
  have g := adj_of_common_vertex ca vc va
  apply noTriangleCore h {x | x = a ∨ x = b ∨ x = c} _ _ a (Or.inl rfl)
  · rintro x (rfl|rfl|rfl) <;> assumption
  · rintro x (rfl|rfl|rfl)
    · exact ⟨b,Or.inr (Or.inl rfl),c,Or.inr (Or.inr rfl),bc,e,adj_symm g⟩
    · exact ⟨c,Or.inr (Or.inr rfl),a,Or.inl rfl,ca,f,adj_symm e⟩
    · exact ⟨a,Or.inl rfl,b,Or.inr (Or.inl rfl),ab,g,adj_symm f⟩

theorem adj_shared_verts {a b : Cell} (h : Adj a b) : (corners a ∩ corners b).card = 2 := by
  simpa [corners,vertices] using (common h).1

end FormalChemResearch.ZZ
open FormalChemResearch.ZZ.Blocks
open Finset FormalChemResearch.ZZ
namespace FormalChemResearch.ZZ.Posets
noncomputable section

def relocate (v : Cell) (S : Finset Cell) := S.map (Equiv.addLeft v).toEmbedding

private def shiftVertex (v : Cell) : Vertex ↪ Vertex :=
  (Equiv.addLeft (v.1-v.2, v.1+2*v.2)).toEmbedding

private theorem corner_shift (v c : Cell) (i : Fin 6) :
    corner (v+c) i = shiftVertex v (corner c i) := by
  ext <;> simp [shiftVertex,corner] <;> ring

private theorem shift_card {α : Type*} [DecidableEq α] (tile : Cell → Finset α)
    (v : Cell) (e : α ↪ α) (transl : ∀ c, tile (v+c) = (tile c).map e) (S : Finset Cell) :
    ((relocate v S).biUnion tile).card = (S.biUnion tile).card := by
  have he : (relocate v S).biUnion tile = (S.biUnion tile).map e := by
    ext x
    simp only [relocate,mem_biUnion,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addLeft]
    constructor
    · rintro ⟨_,⟨c,hc,rfl⟩,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_map.mp (transl c ▸ hx)
      exact ⟨y,⟨c,hc,hy⟩,rfl⟩
    · rintro ⟨y,⟨c,hc,hy⟩,rfl⟩
      exact ⟨v+c,⟨_,hc,rfl⟩,transl c ▸ mem_map.mpr ⟨_,hy,rfl⟩⟩
  rw [he,card_map]

theorem benzenoid_shift {S : Finset Cell} (h : IsBenzenoid S) (v : Cell) :
    IsBenzenoid (relocate v S) := by
  have hv := shift_card corners v (shiftVertex v) (by
    intro c
    ext x
    simp [corners,corner_shift]) S
  have he := shift_card sides v (shiftVertex v).sym2Map (by
    intro c
    ext x
    simp [sides,side,corner_shift]) S
  let m : dualGraph S →g dualGraph (relocate v S) :=
    ⟨fun x => ⟨v+x.val,mem_map.mpr ⟨_,x.property,rfl⟩⟩, by
      rintro x y ⟨i,hxy⟩; exact ⟨i,by change v+y.val = v+x.val+dir i; rw [hxy,add_assoc]⟩⟩
  have onto : Function.Surjective m := by
    rintro ⟨y,hy⟩; obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨a,ha⟩ := h.1
  refine ⟨⟨_,(m ⟨a,ha⟩).property⟩,?_,?_⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨m ⟨a,ha⟩,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := onto y
    exact (h.2.1 _ x).map m
  · change ((relocate v S).biUnion corners).card + (S.map _).card =
        ((relocate v S).biUnion sides).card + 1
    rw [hv,he,card_map]; exact h.2.2

/-- Disjoint systems with a unique adjacent pair share precisely the endpoints and edge of that side. -/
theorem benzenoid_glue {H K : Finset Cell} (hH : IsBenzenoid H) (hK : IsBenzenoid K)
    (dis : Disjoint H K) {a b : Cell} (ha : a ∈ H) (hb : b ∈ K) (ab : Adj a b)
    (unique : ∀ x ∈ H, ∀ y ∈ K, Adj x y → x = a ∧ y = b) : IsBenzenoid (H ∪ K) := by
  classical
  have inter {α : Type} [DecidableEq α] (tiles : Cell → Finset α)
      (touch : ∀ {x y t}, x ≠ y → t ∈ tiles x → t ∈ tiles y → Adj x y) :
      (H.biUnion tiles ∩ K.biUnion tiles) = tiles a ∩ tiles b := by
    ext t; simp only [mem_inter,mem_biUnion]
    constructor
    · rintro ⟨⟨x,hx,tx⟩,y,hy,ty⟩
      obtain ⟨rfl,rfl⟩ := unique x hx y hy (touch (fun e => disjoint_left.mp dis hx (e ▸ hy)) tx ty)
      exact ⟨tx,ty⟩
    · exact fun h => ⟨⟨a,ha,h.1⟩,⟨b,hb,h.2⟩⟩
  have iv := inter corners (fun h hx hy => adj_of_common_vertex h hx hy)
  have ie := inter sides (by
    intro x y t ne hx hy
    induction t using Sym2.inductionOn with
    | _ s u =>
      have hs : s ∈ s(s,u).toFinset := by simp
      exact adj_of_common_vertex ne (endpoints_subset hx hs) (endpoints_subset hy hs))
  let l : dualGraph H →g dualGraph (H ∪ K) := ⟨fun x => ⟨x.val,mem_union_left _ x.property⟩,fun h => h⟩
  let r : dualGraph K →g dualGraph (H ∪ K) := ⟨fun x => ⟨x.val,mem_union_right _ x.property⟩,fun h => h⟩
  refine ⟨⟨a,mem_union_left _ ha⟩,?_,?_⟩
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨l ⟨a,ha⟩,?_⟩
    rintro ⟨x,hx⟩
    rcases mem_union.mp hx with hh|kk
    · exact (hH.2.1 ⟨a,ha⟩ ⟨x,hh⟩).map l
    · have edge : (dualGraph (H∪K)).Adj (l ⟨a,ha⟩) (r ⟨b,hb⟩) := ab
      exact edge.reachable.trans ((hK.2.1 ⟨b,hb⟩ ⟨x,kk⟩).map r)
  · have hv := card_union_add_card_inter (vertices H) (vertices K)
    have he := card_union_add_card_inter (edges H) (edges K)
    have h1 := hH.2.2; have h2 := hK.2.2
    simp only [vertices,edges,union_biUnion,card_union_of_disjoint dis] at *
    change ((H.biUnion corners) ∪ (K.biUnion corners)).card + (H.biUnion corners ∩ K.biUnion corners).card = _ at hv
    rw [iv,adj_shared_verts ab] at hv
    change ((H.biUnion sides) ∪ (K.biUnion sides)).card + (H.biUnion sides ∩ K.biUnion sides).card = _ at he
    rw [ie,adj_shared_edges ab] at he
    unfold corners at hv
    unfold sides at he
    omega

end
end FormalChemResearch.ZZ.Posets

open Finset FormalChemResearch.ZZ
namespace FormalChemResearch.ZZ.Posets
noncomputable section

def leftTriangle : Finset Cell := {(-2,0),(-1,-1),(-1,0)}
def level (n : ℕ) : ℤ := (-(n : ℤ))/2
def heightAt (n : ℕ) : ℤ := level n - (n : ℤ)%2
def pairColumn (n : ℕ) : Finset Cell := {((n : ℤ),heightAt n),((n : ℤ),heightAt n+1)}
def rightCap (n : ℕ) : Finset Cell := insert ((n : ℤ)+1,heightAt n) (pairColumn n)
def strip (n : ℕ) : Finset Cell := leftTriangle ∪ (range n).biUnion pairColumn

/-- The alternating two-cell columns between the fixed left and translated right triangles. -/
def pinnedSystem (n : ℕ) := strip n ∪ rightCap n

private theorem star_benzenoid {S : Finset Cell} {a : Cell} (ha : a ∈ S)
    (star : ∀ b ∈ S, b = a ∨ Adj a b)
    (euler : (vertices S).card + S.card = (edges S).card+1) : IsBenzenoid S := by
  refine ⟨⟨a,ha⟩,(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨a,ha⟩,?_⟩,euler⟩
  rintro ⟨b,hb⟩
  rcases star b hb with rfl | h
  · rfl
  · exact SimpleGraph.Adj.reachable (G := dualGraph S) h

private theorem left_benzenoid : IsBenzenoid leftTriangle := by
  apply star_benzenoid (a := (-2,0)) (by decide)
  · simp [leftTriangle,adj_iff_bounds]
  · decide +kernel

private theorem tile_benzenoid (n : ℕ) : IsBenzenoid (pairColumn n) ∧ IsBenzenoid (rightCap n) := by
  let D : Finset Cell := {(0,0),(0,1)}
  let T : Finset Cell := insert (1,0) D
  have hd : IsBenzenoid D := by
    apply star_benzenoid (a := (0,0)) (by decide)
    · simp [D,adj_iff_bounds]
    · decide +kernel
  have ht : IsBenzenoid T := by
    apply star_benzenoid (a := (0,0)) (by decide)
    · simp [T,D,adj_iff_bounds]
    · decide +kernel
  have hD : relocate (n,heightAt n) D = pairColumn n := by ext c; simp [relocate,D,pairColumn,Prod.mk_add_mk]
  have hT : relocate (n,heightAt n) T = rightCap n := by ext c; simp [relocate,T,D,pairColumn,rightCap,Prod.mk_add_mk]
  exact ⟨hD ▸ benzenoid_shift hd _, hT ▸ benzenoid_shift ht _⟩

private theorem mem_strip {x y : ℤ} {n : ℕ} : (x,y) ∈ strip n ↔
    (x = -2 ∧ y = 0) ∨ (x = -1 ∧ (y = -1 ∨ y = 0)) ∨
    ∃ i < n, x = (i : ℤ) ∧ (y = heightAt i ∨ y = heightAt i + 1) := by
  simp [strip,leftTriangle,pairColumn,Prod.ext_iff, and_or_left,or_assoc]

private theorem mem_right {u v : ℤ} {n : ℕ} : (u,v) ∈ rightCap n ↔
    (u = n ∧ (v = heightAt n ∨ v = heightAt n+1)) ∨ (u = n+1 ∧ v = heightAt n) := by
  simp [rightCap,pairColumn,Prod.ext_iff]; tauto

private def fromCell (n : ℕ) : Cell := ((n:ℤ)-1,(-((n:ℤ)-1))/2)
private def toCell (n : ℕ) : Cell := (n,level n)

private theorem contactPair (n : ℕ) :
    fromCell n ∈ strip n ∧ toCell n ∈ pairColumn n ∧ Adj (fromCell n) (toCell n) := by
  refine ⟨mem_strip.mpr ?_,?_,?_⟩
  · cases n with
    | zero => decide
    | succ i =>
      right; right; refine ⟨i,by omega,?_,?_⟩ <;> simp [level,heightAt] ; omega
  · simp [toCell,pairColumn,heightAt,Prod.ext_iff]; omega
  · rw [adj_iff_bounds]
    simp [fromCell,toCell,level,Prod.ext_iff]; omega

private theorem separation (n : ℕ) : Disjoint (strip n) (rightCap n) := by
  apply disjoint_left.mpr
  rintro ⟨x,y⟩ hx hy
  have hs := mem_strip.mp hx
  have hr := mem_right.mp hy
  rcases hs with h|h|⟨i,hi,h⟩ <;> omega

private theorem seamContact (n : ℕ) (a : Cell) (ha : a ∈ strip n) (b : Cell) (hb : b ∈ rightCap n)
    (hab : Adj a b) : a = fromCell n ∧ b = toCell n := by
  obtain ⟨x,y⟩ := a; obtain ⟨u,v⟩ := b
  have hs := mem_strip.mp ha; have hr := mem_right.mp hb
  have bounds := ((adj_iff_bounds _ _).mp hab).2
  simp only [fromCell,toCell,heightAt,level,Prod.mk.injEq] at *
  rcases hs with h|h|⟨i,hi,h⟩ <;> omega

private theorem strip_succ (n : ℕ) : strip (n+1) = strip n ∪ pairColumn n := by
  ext c; simp [strip,range_add_one]; exact or_congr_right or_comm

private theorem strip_properties (n : ℕ) : IsBenzenoid (strip n) ∧ (strip n).card = 2*n+3 := by
  induction n with
  | zero => simpa [strip] using (And.intro left_benzenoid (by decide : leftTriangle.card = 3))
  | succ n ih =>
    have hsub : pairColumn n ⊆ rightCap n := subset_insert _ _
    have hdis := (separation n).mono_right hsub
    obtain ⟨ha,hb,adj⟩ := contactPair n
    rw [strip_succ]
    refine ⟨benzenoid_glue ih.1 (tile_benzenoid n).1 hdis ha hb adj
      (fun a ha b hb => seamContact n a ha b (hsub hb)),?_⟩
    have hc : (pairColumn n).card = 2 := by simp [pairColumn]
    rw [card_union_of_disjoint hdis,ih.2,hc]; omega

theorem pinnedSystem_benzenoid (n : ℕ) : IsBenzenoid (pinnedSystem n) := by
  obtain ⟨ha,hb,adj⟩ := contactPair n
  exact benzenoid_glue (strip_properties n).1 (tile_benzenoid n).2 (separation n) ha
    (mem_insert_of_mem hb) adj (seamContact n)

theorem pinnedSystem_card (n : ℕ) : (pinnedSystem n).card = 2*n+6 := by
  have hr : (rightCap n).card = 3 := by simp [rightCap,pairColumn]
  rw [pinnedSystem,card_union_of_disjoint (separation n),(strip_properties n).2,hr]

theorem pinnedSystem_internal_vertex (n : ℕ) :
    ∃ v : Vertex, ∃ a ∈ pinnedSystem n, ∃ b ∈ pinnedSystem n, ∃ c ∈ pinnedSystem n,
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ v ∈ corners a ∧ v ∈ corners b ∧ v ∈ corners c := by
  have sub : leftTriangle ⊆ pinnedSystem n := fun _ h => mem_union_left _ (mem_union_left _ h)
  exact ⟨(-1,-2),(-2,0),sub (by decide),(-1,-1),sub (by decide),(-1,0),sub (by decide),by decide⟩

theorem pinnedSystem_not_catacondensed (n : ℕ) : ¬ Catacondensed (pinnedSystem n) := by
  obtain ⟨_,_,ha,_,hb,_,hc,ab,bc,ca,va,vb,vc⟩ := pinnedSystem_internal_vertex n
  exact fun t => t.no_three_at_vertex ha hb hc ab bc ca va vb vc

end
end FormalChemResearch.ZZ.Posets
