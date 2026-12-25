module

public import FormalChemResearch.ZZUnimodality.Examples.PinnedGeometry
public import FormalChemResearch.ZZUnimodality.Examples.TileSums

@[expose] public section
namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Posets FormalChemResearch.ZZ.Blocks
open Finset FormalChemResearch.ZZ FormalChemResearch.ZZ.Posets

theorem pinned_cells (n : ℕ) : pinnedSystem n = strip n ∪ rightCap n := rfl
theorem prefix_zero : strip 0 = leftTriangle := by simp [strip]
theorem prefix_step (n : ℕ) : strip (n+1) = strip n ∪ pairColumn n := by
  ext c; simp [strip,range_add_one]; exact or_congr_right or_comm

def give (n : ℕ) : Vertex := (3*((n:ℤ)/2)+(n:ℤ)%2,(n:ℤ)%2-1)
def keep (n : ℕ) : Vertex := (3*((n:ℤ)/2)+2*((n:ℤ)%2)-1,-((n:ℤ)%2))
def joint (n : ℕ) : Finset Vertex := {give n,keep n}

private theorem corner_bounds (a : Cell) {v : Vertex} (hv : v ∈ corners a) :
    let x := v.1-(a.1-a.2)
    let y := v.2-(a.1+2*a.2)
    (-1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x+y ∧ x+y ≤ 1) := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hv
  fin_cases i <;> simp [corner,dir]

private theorem mem_prefix {a b : ℤ} {n : ℕ} (h : (a,b) ∈ strip n) :
    (a = -2 ∧ b = 0) ∨ (a = -1 ∧ (b = -1 ∨ b = 0)) ∨
      (0 ≤ a ∧ a < n ∧ (b = (-a)/2-a%2 ∨ b = (-a)/2-a%2+1)) := by
  simp only [strip,leftTriangle,pairColumn,mem_union,mem_insert,mem_singleton,mem_biUnion,
    mem_range,Prod.mk.injEq,heightAt,level] at h
  rcases h with h | ⟨i,hi,h⟩ <;> omega

theorem prefix_cap_overlap (n : ℕ) : vertices (strip n) ∩ vertices (rightCap n) ⊆ joint n := by
  rintro ⟨u,v⟩ h
  obtain ⟨⟨a,b⟩,hp,hv⟩ := mem_biUnion.mp (mem_inter.mp h).1
  obtain ⟨⟨c,d⟩,hc,hw⟩ := mem_biUnion.mp (mem_inter.mp h).2
  have ha := mem_prefix hp
  have hl := corner_bounds _ hv
  have hr := corner_bounds _ hw
  dsimp only at hl hr
  simp only [rightCap,pairColumn,mem_insert,mem_singleton,Prod.mk.injEq,heightAt,level] at hc
  simp only [joint,keep,give,mem_insert,mem_singleton,Prod.mk.injEq]
  have hsep : c ≤ a+1 := by omega
  have hprev : a = (n:ℤ)-1 ∧ c = (n:ℤ) := by omega
  obtain ⟨ea,ec⟩ := hprev
  subst a; subst c
  rcases ha with h|h|h <;> omega

theorem next_seam_disjoint (n : ℕ) : Disjoint (vertices (strip n)) (joint (n+1)) := by
  apply disjoint_left.mpr
  rintro ⟨u,v⟩ hp hs
  obtain ⟨⟨a,b⟩,ha,hv⟩ := mem_biUnion.mp hp
  have h := mem_prefix ha
  have hl := corner_bounds _ hv
  dsimp only at hl
  simp only [joint,keep,give,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_succ] at hs
  omega

def cellShift (k : ℕ) : Cell ↪ Cell := (Equiv.addLeft (2*(k:ℤ),-(k:ℤ))).toEmbedding
def vertexShift (k : ℕ) : Vertex ↪ Vertex := (Equiv.addLeft (3*(k:ℤ),0)).toEmbedding

theorem column_shift (k r : ℕ) : pairColumn (2*k+r) = (pairColumn r).map (cellShift k) := by
  simp only [pairColumn,map_insert,map_singleton,cellShift,Equiv.coe_toEmbedding,Equiv.coe_addLeft,
    Prod.mk_add_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,heightAt,level]
  congr 2 <;> first | omega | (congr 1; omega)

theorem cap_shift (k r : ℕ) : rightCap (2*k+r) = (rightCap r).map (cellShift k) := by
  simp only [rightCap,map_insert,column_shift,cellShift,Equiv.coe_toEmbedding,Equiv.coe_addLeft,
    Prod.mk_add_mk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,heightAt,level]
  congr 2; omega

theorem give_shift (k r : ℕ) : give (2*k+r) = vertexShift k (give r) := by
  simp [give,vertexShift,Prod.mk_add_mk]; omega

theorem keep_shift (k r : ℕ) : keep (2*k+r) = vertexShift k (keep r) := by
  simp [keep,vertexShift,Prod.mk_add_mk]; omega

theorem seam_shift (k r : ℕ) : joint (2*k+r) = (joint r).map (vertexShift k) := by
  simp [joint,give_shift,keep_shift]

theorem shiftedCorner (k : ℕ) (c : Cell) (i : Fin 6) :
    corner (cellShift k c) i = vertexShift k (corner c i) := by
  ext <;> simp [corner,cellShift,vertexShift] <;> ring

theorem shift_face (k : ℕ) (c : Cell) :
    corners (cellShift k c) = (corners c).map (vertexShift k) := by
  ext; simp [corners,shiftedCorner]

theorem shift_verts (k : ℕ) (H : Finset Cell) :
    vertices (H.map (cellShift k)) = (vertices H).map (vertexShift k) := by
  induction H using Finset.induction_on with
  | empty => simp [vertices]
  | insert c H _ ih =>
    have step := shift_face k c
    unfold corners at step
    simp only [map_insert,vertices,biUnion_insert,map_union] at ih ⊢
    rw [step]
    rw [ih]

theorem seam_in_column (n : ℕ) : joint n ⊆ vertices (pairColumn n) := by
  have e : ∀ r ∈ [0,1], joint r ⊆ vertices (pairColumn r) := by decide +kernel
  let k := n/2
  let r := n%2
  have ne : n = 2*k+r := by dsimp [k,r]; omega
  have hr : r ∈ [0,1] := by simp [r]; omega
  calc
    joint n = (joint r).map (vertexShift k) := by conv_lhs => rw [ne,seam_shift]
    _ ⊆ (vertices (pairColumn r)).map (vertexShift k) := map_subset_map.mpr (e r hr)
    _ = vertices (pairColumn n) := by conv_rhs => rw [ne,column_shift,shift_verts]

theorem seam_distinct (n : ℕ) : give n ≠ keep n := by
  simp [give,keep,Prod.ext_iff]; omega

theorem next_seam_in_column (n : ℕ) : joint (n+1) ⊆ vertices (pairColumn n) := by
  have e : ∀ r ∈ [0,1], joint (r+1) ⊆ vertices (pairColumn r) := by decide +kernel
  let k := n/2
  let r := n%2
  have ne : n = 2*k+r := by dsimp [k,r]; omega
  have hr : r ∈ [0,1] := by simp [r]; omega
  calc
    joint (n+1) = (joint (r+1)).map (vertexShift k) := by conv_lhs => rw [ne,Nat.add_assoc,seam_shift]
    _ ⊆ (vertices (pairColumn r)).map (vertexShift k) := map_subset_map.mpr (e r hr)
    _ = vertices (pairColumn n) := by conv_rhs => rw [ne,column_shift,shift_verts]

theorem seam_in_prefix (n : ℕ) : joint n ⊆ vertices (strip n) := by
  cases n with
  | zero => rw [prefix_zero]; decide +kernel
  | succ n =>
    rw [prefix_step]
    exact (next_seam_in_column n).trans (biUnion_subset_biUnion_of_subset_left _ subset_union_right)

end FormalChemResearch.ZZ.Pinned

namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Posets FormalChemResearch.ZZ.Blocks
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ Finset Polynomial
noncomputable section

private def tileEmbedding (k : ℕ) : Tile ↪ Tile :=
  (cellShift k).sumMap (vertexShift k).sym2Map

private theorem tile_shift_face (k : ℕ) (t : Tile) :
    sites (tileEmbedding k t) = (sites t).map (vertexShift k) := by
  cases t with
  | inl c => exact shift_face k c
  | inr e =>
    induction e using Sym2.inductionOn with
    | _ a b =>
      change s(vertexShift k a,vertexShift k b).toFinset = (s(a,b).toFinset).map _
      simp [Sym2.toFinset_mk_eq]

private theorem shift_edges (k : ℕ) (H : Finset Cell) :
    edges (H.map (cellShift k)) = (edges H).map (vertexShift k).sym2Map := by
  have he (c : Cell) : sides (cellShift k c) = (sides c).map (vertexShift k).sym2Map := by
    ext e
    simp [sides,side,shiftedCorner,Function.Embedding.sym2Map]
  induction H using Finset.induction_on with
  | empty => simp [edges]
  | insert c H _ ih =>
    unfold sides at he
    simp only [map_insert,edges,biUnion_insert,map_union] at ih ⊢
    rw [he]
    rw [ih]

private theorem shift_pool (k : ℕ) (H : Finset Cell) :
    allTiles (H.map (cellShift k)) = (allTiles H).map (tileEmbedding k) := by
  ext (c|e) <;> simp [allTiles,shift_edges,tileEmbedding,mem_map,Sum.exists,Function.Embedding.coe_sumMap]

private theorem shift_foot (k : ℕ) (s : Finset Tile) :
    covered (s.map (tileEmbedding k)) = (covered s).map (vertexShift k) := by
  induction s using Finset.induction_on with
  | empty => simp [covered]
  | insert t s _ ih =>
    simp only [covered,map_insert,biUnion_insert,map_union,tile_shift_face] at *
    rw [ih]

private theorem shift_pack (k : ℕ) (s : Finset Tile) :
    packs (s.map (tileEmbedding k)) ↔ packs s := by
  constructor
  · intro h x hx y hy ne
    apply (disjoint_map (vertexShift k)).mp
    rw [← tile_shift_face,← tile_shift_face]
    exact h (mem_map_of_mem _ hx) (mem_map_of_mem _ hy) ((tileEmbedding k).injective.ne ne)
  · intro h x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    change Disjoint (sites (tileEmbedding k a)) (sites (tileEmbedding k b))
    rw [tile_shift_face,tile_shift_face,disjoint_map]
    exact h ha hb (fun e => ne (congrArg _ e))

theorem translated_poly (k : ℕ) (H : Finset Cell) (R : Finset Vertex) :
    packingPoly (allTiles (H.map (cellShift k))) (R.map (vertexShift k)) = packingPoly (allTiles H) R := by
  classical
  rw [shift_pool,tile_sum,tile_sum]
  symm
  apply sum_bij (fun s _ => s.map (tileEmbedding k))
  · exact fun s hs => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp hs))
  · exact fun _ _ _ _ he => Finset.map_injective _ he
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨s,mem_powerset.mpr hs,rfl⟩
  · intro s _
    have tileWeight (t : Tile) : markCount (tileEmbedding k t) = markCount t := by cases t <;> rfl
    simp [tileTerm,shift_pack,shift_foot,tileWeight]

end
end FormalChemResearch.ZZ.Pinned

namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Posets FormalChemResearch.ZZ.Blocks
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ Finset Polynomial
noncomputable section

private def leftList : List Cell := [(-2,0),(-1,-1),(-1,0)]
private def columnList (n : ℕ) : List Cell := [(n,heightAt n),(n,heightAt n+1)]
private def capList (n : ℕ) : List Cell := ((n:ℤ)+1,heightAt n) :: columnList n

private def census (cs : List Cell) (R : Finset Vertex) :=
  tileDegrees (orderedTiles cs) R

private theorem census_poly (cs : List Cell) (R : Finset Vertex) :
    packingPoly (allTiles cs.toFinset) R = degreeSum (census cs R) := by
  exact local_enumeration cs R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem left_census : ∀ U ⊆ joint 0,
    census leftList (vertices leftTriangle \ U) = if U = {give 0} then [0,0,0,1,1] else [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem column_census : ∀ r ∈ [0,1], ∀ U ⊆ joint (r+1),
    census (columnList r) ((vertices (pairColumn r) \ {keep r}) \ U) =
      if U = {give (r+1)} then [0,0,1] else [] := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem cap_census : ∀ r ∈ [0,1],
    census (capList r) (vertices (rightCap r) \ {keep r}) = [0,0,0,1,1] := by
  decide +kernel

theorem left_profile (U : Finset Vertex) (h : U ⊆ joint 0) :
    packingPoly (allTiles leftTriangle) (vertices leftTriangle \ U) = if U = {give 0} then 3+2*X else 0 := by
  have c := census_poly leftList (vertices leftTriangle \ U)
  change packingPoly (allTiles leftTriangle) _ = _ at c
  rw [c,left_census _ h]
  split <;> simp [degreeSum]
  ring

theorem column_profile_small {r : ℕ} (hr : r ∈ [0,1]) (U : Finset Vertex) (h : U ⊆ joint (r+1)) :
    packingPoly (allTiles (pairColumn r)) ((vertices (pairColumn r) \ {keep r}) \ U) =
      if U = {give (r+1)} then 2+X else 0 := by
  have c := census_poly (columnList r) ((vertices (pairColumn r) \ {keep r}) \ U)
  rw [show (columnList r).toFinset = pairColumn r by simp [columnList,pairColumn]] at c
  rw [c,column_census _ hr _ h]
  split <;> simp [degreeSum]
  ring

theorem cap_profile_small {r : ℕ} (hr : r ∈ [0,1]) :
    packingPoly (allTiles (rightCap r)) (vertices (rightCap r) \ {keep r}) = 3+2*X := by
  have c := census_poly (capList r) (vertices (rightCap r) \ {keep r})
  rw [show (capList r).toFinset = rightCap r by simp [capList,columnList,rightCap,pairColumn]] at c
  rw [c,cap_census _ hr]
  simp [degreeSum]; ring

end
end FormalChemResearch.ZZ.Pinned

namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Posets FormalChemResearch.ZZ.Blocks
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ FormalChemResearch.ZZ.Posets Finset Polynomial
noncomputable section

private theorem column_profile (n : ℕ) (U : Finset Vertex) (hu : U ⊆ joint (n+1)) :
    packingPoly (allTiles (pairColumn n)) ((vertices (pairColumn n) \ {keep n}) \ U) =
      if U = {give (n+1)} then 2+X else 0 := by
  have lift (k r : ℕ) (hr : r ∈ [0,1]) (D : Finset Vertex) (hd : D ⊆ joint (r+1)) :
      packingPoly (allTiles (pairColumn (2*k+r))) ((vertices (pairColumn (2*k+r)) \ {keep (2*k+r)}) \
        D.map (vertexShift k)) =
        if D.map (vertexShift k) = {give (2*k+r+1)} then 2+X else 0 := by
    rw [column_shift,shift_verts,keep_shift,Nat.add_assoc,give_shift,
      ← map_singleton,← Finset.map_sdiff,← Finset.map_sdiff,translated_poly,column_profile_small hr D hd]
    rw [← Finset.map_singleton (vertexShift k) (give (r+1))]
    simp only [Finset.map_inj]
  let k := n/2
  let r := n%2
  have he : n = 2*k+r := by dsimp [k,r]; omega
  have small : r ∈ [0,1] := by simp [r]; omega
  have sub : U ⊆ (joint (r+1)).map (vertexShift k) := by
    convert hu using 1
    conv_rhs => rw [he,Nat.add_assoc,seam_shift]
  obtain ⟨D,hd,rfl⟩ := subset_map_iff.mp sub
  conv_lhs => rw [he]
  conv_rhs => rw [he]
  exact lift k r small D hd

private theorem cap_profile (n : ℕ) :
    packingPoly (allTiles (rightCap n)) (vertices (rightCap n) \ {keep n}) = 3+2*X := by
  let k := n/2
  let r := n%2
  have he : n = 2*k+r := by dsimp [k,r]; omega
  conv_lhs => rw [he,cap_shift,shift_verts,keep_shift,← map_singleton,← Finset.map_sdiff,translated_poly]
  exact cap_profile_small (by simp [r]; omega)

private theorem prefix_profile (n : ℕ) (U : Finset Vertex) (hu : U ⊆ joint n) :
    packingPoly (allTiles (strip n)) (vertices (strip n) \ U) =
      if U = {give n} then (3+2*X)*(2+X)^n else 0 := by
  induction n generalizing U with
  | zero => simpa [prefix_zero] using left_profile U hu
  | succ n ih =>
    rw [prefix_step]
    have sub : vertices (pairColumn n) ⊆ vertices (rightCap n) :=
      biUnion_subset_biUnion_of_subset_left _ (subset_insert ..)
    have c : vertices (strip n) ∩ vertices (pairColumn n) ⊆ joint n := fun z hz =>
      prefix_cap_overlap n (mem_inter.mpr ⟨(mem_inter.mp hz).1,sub (mem_inter.mp hz).2⟩)
    rw [join_cells (seam_distinct n) c (seam_in_prefix n) (seam_in_column n)
      ((next_seam_disjoint n).mono_right hu) ih,column_profile n U hu]
    split <;> simp [pow_succ,mul_assoc]

theorem pinnedSystem_zzPoly (n : ℕ) :
    zzPoly (pinnedSystem n) = (3+2*X)^2*(2+X)^n := by
  rw [zz_tile,pinned_cells]
  have sub : vertices (pairColumn n) ⊆ vertices (rightCap n) :=
    biUnion_subset_biUnion_of_subset_left _ (subset_insert ..)
  have h := join_cells (seam_distinct n) (prefix_cap_overlap n) (seam_in_prefix n)
    ((seam_in_column n).trans sub) (U := ∅) (disjoint_empty_right _) (prefix_profile n)
  simp only [sdiff_empty,cap_profile] at h
  rw [h]; ring

end
end FormalChemResearch.ZZ.Pinned
