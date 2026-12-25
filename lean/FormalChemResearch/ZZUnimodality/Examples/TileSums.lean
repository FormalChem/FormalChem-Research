module

public import FormalChemResearch.ZZUnimodality.Blocks.Tiles

@[expose] public section
namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ Finset Polynomial
noncomputable section


def markCount : Tile → ℕ
  | .inl _ => 1
  | .inr _ => 0

def tileTerm (s : Finset Tile) (R : Finset Vertex) : ℕ[X] := by
  classical exact if packs s ∧ covered s = R then X ^ (∑ t ∈ s, markCount t) else 0

theorem tile_sum (A : Finset Tile) (R : Finset Vertex) :
    packingPoly A R = ∑ s ∈ A.powerset, tileTerm s R := by
  classical
  unfold packingPoly tileTerm
  apply sum_congr rfl
  intro s _
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl
  intro t _
  cases t <;> simp [markCount] <;> rfl

private theorem union_sums {α : Type*} [DecidableEq α] {A B : Finset α}
    (dis : Disjoint A B) (f : Finset α → ℕ[X]) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ r ∈ B.powerset, ∑ p ∈ A.powerset, f (p ∪ r) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp
  | insert b B hb ih =>
    have ab := Finset.disjoint_left.mp dis
    have ha : b ∉ A := fun h => ab h (mem_insert_self ..)
    rw [union_insert, sum_powerset_insert (by simp [ha,hb]),sum_powerset_insert hb]
    rw [ih (dis.mono_right (subset_insert ..)) f]
    have e : (∑ t ∈ (A ∪ B).powerset, f (insert b t)) =
        ∑ r ∈ B.powerset, ∑ p ∈ A.powerset, f (insert b (p ∪ r)) := by
      exact ih (dis.mono_right (subset_insert ..)) (fun t => f (insert b t))
    simp only [e,union_insert]

private theorem union_packing {p r : Finset Tile} (dis : Disjoint p r) :
    packs (p ∪ r) ↔ packs p ∧ packs r ∧ Disjoint (covered p) (covered r) := by
  rw [packs,coe_union,Set.pairwiseDisjoint_union]
  simp only [covered,disjoint_biUnion_left,disjoint_biUnion_right]
  constructor
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun b hb a ha => cross ha hb (fun eq => disjoint_left.mp dis ha (eq ▸ hb))⟩
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun _ ha _ hb _ => cross _ hb _ ha⟩

open scoped Classical in
private theorem splitTerm {p r : Finset Tile} (dis : Disjoint p r) (R : Finset Vertex) :
    tileTerm (p ∪ r) R =
      if packs r ∧ covered r ⊆ R then tileTerm p (R \ covered r) * X ^ (∑ t ∈ r, markCount t) else 0 := by
  classical
  have eq : packs (p∪r) ∧ covered (p∪r) = R ↔
      (packs r ∧ covered r ⊆ R) ∧ (packs p ∧ covered p = R \ covered r) := by
    simp only [union_packing dis,covered,union_biUnion]
    constructor
    · rintro ⟨⟨hp,hr,h⟩,rfl⟩
      exact ⟨⟨hr,subset_union_right⟩,hp,by rw [union_sdiff_right,sdiff_eq_self_of_disjoint h]⟩
    · rintro ⟨⟨hr,sub⟩,hp,eq⟩
      exact ⟨⟨hp,hr,eq ▸ sdiff_disjoint⟩,by
        rw [eq,sdiff_union_of_subset sub]⟩
  unfold tileTerm
  simp only [eq,sum_union dis,pow_add]
  split_ifs <;> simp_all

open scoped Classical in
theorem expand_tiles {A B : Finset Tile} (dis : Disjoint A B) (R : Finset Vertex) :
    packingPoly (A ∪ B) R = ∑ r ∈ B.powerset,
      if packs r ∧ covered r ⊆ R then packingPoly A (R \ covered r) * X ^ (∑ t ∈ r, markCount t) else 0 := by
  classical
  rw [tile_sum,union_sums dis]
  apply sum_congr rfl
  intro r hr
  have rb := mem_powerset.mp hr
  by_cases h : packs r ∧ covered r ⊆ R
  · rw [ite_eq_left h,tile_sum,sum_mul]
    exact sum_congr rfl fun p hp => by rw [splitTerm (dis.mono (mem_powerset.mp hp) rb),ite_eq_left h]
  · simp only [h,ite_false]
    exact sum_eq_zero fun p hp => by rw [splitTerm (dis.mono (mem_powerset.mp hp) rb),ite_eq_right h]

theorem tile_outside {A : Finset Tile} {R : Finset Vertex} (outside : ¬ R ⊆ covered A) :
    packingPoly A R = 0 := by
  rw [tile_sum]
  apply sum_eq_zero
  intro s hs
  have sub := biUnion_subset_biUnion_of_subset_left sites (mem_powerset.mp hs)
  have ne : covered s ≠ R := fun eq => outside (eq ▸ sub)
  simp [tileTerm,ne]

/-- A prefix with just one feasible boundary state factors against any continuation. -/
theorem forced_boundary {A B : Finset Tile} {V S R : Finset Vertex} {x : Vertex} {p : ℕ[X]}
    (dis : Disjoint A B) (spanA : covered A ⊆ V) (inside : V ⊆ R)
    (joint : V ∩ covered B ⊆ S) (xs : x ∈ S) (sv : S ⊆ V)
    (transfer : ∀ U ⊆ S, packingPoly A (V \ U) = if U = {x} then p else 0) :
    packingPoly (A ∪ B) R = p * packingPoly B (R \ (V \ {x})) := by
  classical
  rw [expand_tiles dis,tile_sum,mul_sum]
  apply sum_congr rfl
  intro r hr
  let F := covered r
  have fs : F ⊆ covered B := biUnion_subset_biUnion_of_subset_left _ (mem_powerset.mp hr)
  have us : V ∩ F ⊆ S := fun z hz => joint (mem_inter.mpr ⟨(mem_inter.mp hz).1,fs (mem_inter.mp hz).2⟩)
  have xv := sv xs
  by_cases pack : packs r
  · by_cases fr : F ⊆ R
    · rw [ite_eq_left ⟨pack,fr⟩]
      by_cases fits : R \ F ⊆ V
      · have eq : R \ F = V \ (V ∩ F) := by
          ext z
          simp only [mem_sdiff,mem_inter]
          have f := @fits z
          simp only [mem_sdiff] at f
          grind
        rw [eq,transfer _ us]
        have state : V ∩ F = {x} ↔ F = R \ (V \ {x}) := by
          constructor <;> intro e <;> ext z
          · have ev := Finset.ext_iff.mp e z
            have f := @fits z
            simp only [mem_sdiff,mem_inter,mem_singleton] at *
            grind
          · have ev := Finset.ext_iff.mp e z
            simp only [mem_sdiff,mem_inter,mem_singleton] at *
            grind
        unfold tileTerm
        change (if V ∩ F = {x} then p else 0) * _ =
          p * (if packs r ∧ F = _ then _ else _)
        simp only [state]
        split_ifs <;> simp_all
      · have no : F ≠ R \ (V \ {x}) := by
          rintro e
          apply fits
          rw [e]
          exact fun z hz => by
            simp only [mem_sdiff,mem_singleton] at hz
            tauto
        rw [tile_outside (fun h => fits (h.trans spanA)),zero_mul]
        simp [tileTerm,show covered r ≠ _ from no]
    · have no : F ≠ R \ (V \ {x}) := fun e => fr (e ▸ sdiff_subset)
      simp [tileTerm,pack,show ¬ covered r ⊆ R from fr,show covered r ≠ _ from no]
  · simp [tileTerm,pack]

end
end FormalChemResearch.ZZ.Pinned

namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ Finset Polynomial
noncomputable section

def allTiles (H : Finset Cell) := H.disjSum (edges H)

private theorem edge_size {H : Finset Cell} {e : Edge} (h : e ∈ edges H) :
    e.toFinset.card = 2 := by
  obtain ⟨a,_,hx⟩ := mem_biUnion.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have ne := (corner_injective a).ne ((by decide : ∀ i : Fin 6, i ≠ i+1) i)
  simp [side,Sym2.toFinset_mk_eq,ne]

theorem pool_size {H : Finset Cell} {t : Tile} (h : t ∈ allTiles H) : 2 ≤ (sites t).card := by
  cases t with
  | inl c => rw [sites,faceVerts_card]; decide
  | inr e => exact (edge_size (inr_mem_disjSum.mp h)).ge

theorem foot_pool (H : Finset Cell) : covered (allTiles H) = vertices H := by
  ext v
  constructor
  · intro h
    obtain ⟨c|e,ht,hv⟩ := mem_biUnion.mp h
    · exact mem_biUnion.mpr ⟨_,inl_mem_disjSum.mp ht,hv⟩
    · obtain ⟨c,hc,he⟩ := mem_biUnion.mp (inr_mem_disjSum.mp ht)
      exact mem_biUnion.mpr ⟨c,hc,endpoints_subset he hv⟩
  · intro h
    obtain ⟨c,hc,hv⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨Sum.inl c,inl_mem_disjSum.mpr hc,hv⟩

theorem pool_union (H K : Finset Cell) : allTiles (H∪K) = allTiles H ∪ allTiles K := by
  ext (c|e) <;> simp [allTiles,edges,union_biUnion]

theorem zz_tile (H : Finset Cell) : zzPoly H = packingPoly (allTiles H) (vertices H) := by
  let e : Edge := s((0,0),(0,0))
  have absent : e ∉ edges H := by
    intro he
    have eq := edge_size he
    simp [e,Sym2.toFinset_mk_eq] at eq
  have no : ∀ p ∈ packed H, e ∉ p.2 := by
    rintro ⟨S,M⟩ hp h
    exact absent ((mem_packed.mp hp).2.1 h)
  have z : usingSide H e = 0 := Finset.sum_eq_zero fun p h =>
    ((no p (mem_filter.mp h).1) (mem_filter.mp h).2).elim
  rw [split_on_edge H e,z,zero_add,avoid_packing]
  simp [tilesAwayFrom,allTiles,erase_eq_of_notMem absent]

private theorem prune {A B : Finset Tile} {R : Finset Vertex}
    (sub : A ⊆ B) (forbidden : ∀ t ∈ B, t ∉ A → ¬ sites t ⊆ R) :
    packingPoly A R = packingPoly B R := by
  rw [tile_sum,tile_sum]
  apply Finset.sum_subset (powerset_mono.mpr sub)
  intro s hs no
  have sb := mem_powerset.mp hs
  obtain ⟨t,ht,miss⟩ := Finset.not_subset.mp (fun h => no (mem_powerset.mpr h))
  have ne : covered s ≠ R := by
    rintro rfl
    exact forbidden t (sb ht) miss (fun v hv => mem_biUnion.mpr ⟨t,ht,hv⟩)
  simp [tileTerm,ne]

/-- Split the original tile allTiles at a two-vertex joint. The single surviving
prefix state also excludes every tile common to the two pools. -/
theorem join_cells {H K : Finset Cell} {x y : Vertex} {U : Finset Vertex} {p : ℕ[X]}
    (ne : x ≠ y) (seamContact : vertices H ∩ vertices K ⊆ {x,y})
    (inH : {x,y} ⊆ vertices H) (inK : {x,y} ⊆ vertices K)
    (outside : Disjoint (vertices H) U)
    (transfer : ∀ D ⊆ ({x,y} : Finset Vertex), packingPoly (allTiles H) (vertices H \ D) =
      if D = {x} then p else 0) :
    packingPoly (allTiles (H ∪ K)) (vertices (H ∪ K) \ U) =
      p * packingPoly (allTiles K) ((vertices K \ {y}) \ U) := by
  classical
  let A := allTiles H
  let B := allTiles K \ A
  let R := vertices (H ∪ K) \ U
  have vun : vertices (H ∪ K) = vertices H ∪ vertices K := union_biUnion ..
  have bu : covered B ⊆ vertices K := (foot_pool K) ▸ biUnion_subset_biUnion_of_subset_left _ sdiff_subset
  have hin : vertices H ⊆ R := fun z hz =>
    mem_sdiff.mpr ⟨vun ▸ mem_union_left _ hz, fun h => disjoint_left.mp outside hz h⟩
  have hv : vertices H ∩ covered B ⊆ {x,y} := fun z hz =>
    seamContact (mem_inter.mpr ⟨(mem_inter.mp hz).1,bu (mem_inter.mp hz).2⟩)
  have split := forced_boundary (A := A) (B := B) (R := R) disjoint_sdiff
    (foot_pool H).le hin hv (mem_insert_self ..) inH transfer
  have hu : A ∪ B = allTiles (H∪K) := by rw [pool_union]; exact union_sdiff_self_eq_union
  rw [hu] at split
  rw [split]
  congr 1
  have eq : R \ (vertices H \ {x}) = (vertices K \ {y}) \ U := by
    ext z
    have cc := @seamContact z
    have xx := inK (mem_insert_self x {y})
    have yy := inH (show y ∈ ({x,y} : Finset Vertex) by simp)
    simp only [R,vun,mem_sdiff,mem_singleton,mem_union,mem_inter,mem_insert] at *
    grind
  rw [eq]
  refine prune sdiff_subset ?_
  intro t ht miss sub
  have ta : t ∈ A := by simpa [B,ht] using miss
  have single : sites t ⊆ {x} := by
    intro v h
    have vH : v ∈ vertices H := foot_pool H ▸ mem_biUnion.mpr ⟨t,ta,h⟩
    obtain ⟨hK,ny⟩ := mem_sdiff.mp (mem_sdiff.mp (sub h)).1
    have key := seamContact (mem_inter.mpr ⟨vH,hK⟩)
    simpa [mem_insert,ny] using key
  have hc := card_le_card single
  have htwo := pool_size ht
  simp at hc
  omega

end
end FormalChemResearch.ZZ.Pinned

namespace FormalChemResearch.ZZ.Pinned
open FormalChemResearch.ZZ.Blocks FormalChemResearch.ZZ Finset Polynomial

/-- Sextet counts of the exact covers, with one entry per cover. -/
def tileDegrees : List Tile → Finset Vertex → List ℕ
  | [], R => if R = ∅ then [0] else []
  | t::ts, R => tileDegrees ts R ++
      (if sites t ⊆ R then (tileDegrees ts (R \ sites t)).map (· + markCount t) else [])

noncomputable def degreeSum (ds : List ℕ) : ℕ[X] := (ds.map fun d => (X : ℕ[X]) ^ d).sum

private theorem gen_add (ds : List ℕ) (k : ℕ) :
    degreeSum (ds.map (· + k)) = degreeSum ds * X^k := by
  induction ds with
  | nil => simp [degreeSum]
  | cons a ds ih =>
    simp only [degreeSum,List.map_cons,List.sum_cons,pow_add,add_mul] at *
    rw [ih]

theorem enumerate_tiles (ts : List Tile) (distinct : ts.Nodup) (R : Finset Vertex) :
    packingPoly ts.toFinset R = degreeSum (tileDegrees ts R) := by
  classical
  induction ts generalizing R with
  | nil =>
    simp only [List.toFinset_nil,tile_sum,powerset_empty,sum_singleton,tileTerm,
      covered,biUnion_empty,packs,coe_empty,Set.pairwiseDisjoint_empty,true_and,
      sum_empty,pow_zero,tileDegrees,degreeSum]
    by_cases he : R = ∅ <;> simp [he,eq_comm]
  | cons t ts ih =>
    obtain ⟨ht,nd⟩ := List.nodup_cons.mp distinct
    have dis : Disjoint ts.toFinset {t} := by simpa using ht
    have two : ({t} : Finset Tile).powerset = {∅,{t}} := by
      ext r
      simp [Finset.subset_singleton_iff]
    rw [List.toFinset_cons,← union_singleton,expand_tiles dis,two]
    simp only [sum_insert (by simp : (∅ : Finset Tile) ∉ {{t}}),sum_singleton,
      packs,coe_empty,Set.pairwiseDisjoint_empty,coe_singleton,Set.pairwiseDisjoint_singleton,
      covered,biUnion_empty,empty_subset,true_and,ite_true,sdiff_empty,sum_empty,pow_zero,mul_one,
      singleton_biUnion,ih nd,tileDegrees]
    rw [show ∀ a b, degreeSum (a++b) = degreeSum a + degreeSum b from
      fun _ _ => by simp [degreeSum]]
    by_cases h : sites t ⊆ R
    · simp [h,gen_add]
    · simp [h,degreeSum]

def orderedTiles (cs : List Cell) : List Tile :=
  (cs.dedup.map Sum.inl) ++
    ((cs.flatMap fun c => (List.finRange 6).map (side c)).dedup.map Sum.inr)

theorem tileList_pool (cs : List Cell) :
    (orderedTiles cs).toFinset = cs.toFinset.disjSum (edges cs.toFinset) := by
  ext (c|e) <;> simp [orderedTiles,edges]

theorem local_enumeration (cs : List Cell) (R : Finset Vertex) :
    packingPoly (cs.toFinset.disjSum (edges cs.toFinset)) R = degreeSum (tileDegrees (orderedTiles cs) R) := by
  rw [← tileList_pool]
  apply enumerate_tiles
  apply List.nodup_append'.mpr
  refine ⟨(List.nodup_dedup _).map Sum.inl_injective,
    (List.nodup_dedup _).map Sum.inr_injective,?_⟩
  intro a ha hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  simp at hb

end FormalChemResearch.ZZ.Pinned
