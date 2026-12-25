module

public import FormalChemResearch.ZZUnimodality.Blocks.Growth
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace FormalChemResearch.ZZ.Blocks
open Polynomial
private theorem support_erase {M : Finset Edge} {e : Edge} (he : e ∈ M)
    (pw : (M : Set Edge).Pairwise (fun a b => Disjoint a.toFinset b.toFinset)) :
    footprint (M.erase e) = footprint M \ e.toFinset := by
  ext v
  simp only [footprint, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro ⟨f,⟨hne,hf⟩,hv⟩
    exact ⟨⟨f,hf,hv⟩,fun h => Finset.disjoint_left.mp (pw hf he hne) hv h⟩
  · rintro ⟨⟨f,hf,hv⟩,h⟩
    exact ⟨f,⟨fun eq => h (eq ▸ hv),hf⟩,hv⟩

noncomputable def usingSide (H : Finset Cell) (e : Edge) : ℕ[X] :=
  ∑ p ∈ (packed H).filter (fun p => e ∈ p.2), X ^ p.1.card

noncomputable def avoidingSide (H : Finset Cell) (e : Edge) : ℕ[X] :=
  ∑ p ∈ (packed H).filter (fun p => e ∉ p.2), X ^ p.1.card

theorem split_on_edge (H : Finset Cell) (e : Edge) :
    zzPoly H = usingSide H e + avoidingSide H e :=
  by rw [zz_packed]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

def Hole (H : System) (e : Edge) (S : System) (M : Finset Edge) : Prop :=
  PacksRegion H S M (vertices H \ e.toFinset)

theorem edge_verts {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    e.toFinset ⊆ vertices H := by
  obtain ⟨a,ha,ea⟩ := Finset.mem_biUnion.mp he
  exact fun _ hv => Finset.mem_biUnion.mpr ⟨a,ha,endpoints_subset ea hv⟩

theorem vacant_iff_insert_port {H S : Finset Cell} {M : Finset Edge} {e : Edge}
    (he : e ∈ edges H) :
    Hole H e S M ↔ e ∉ M ∧ PacksRegion H S (insert e M) (vertices H) := by
  constructor
  · rintro ⟨sh,me,ps,pm,dis,un⟩
    have ds : Disjoint e.toFinset (vertices S) := by
      apply Finset.disjoint_sdiff.mono_right
      rw [← un]
      exact Finset.subset_union_left
    have dm : Disjoint e.toFinset (footprint M) := by
      apply Finset.disjoint_sdiff.mono_right
      rw [← un]
      exact Finset.subset_union_right
    have em (f) (hf : f ∈ M) : Disjoint e.toFinset f.toFinset :=
      dm.mono_right fun _ hx => Finset.mem_biUnion.mpr ⟨f,hf,hx⟩
    have en : e ∉ M := by
      intro hf
      obtain ⟨x,y⟩ := e
      exact Finset.disjoint_left.mp (em _ hf) (by simp : x ∈ s(x,y).toFinset) (by simp)
    refine ⟨en,sh,Finset.insert_subset he me,ps,?_,?_,?_⟩
    · rw [Finset.coe_insert, Set.PairwiseDisjoint, Set.pairwise_insert]
      exact ⟨pm,fun f hf _ => ⟨em f hf,(em f hf).symm⟩⟩
    · simpa [Finset.biUnion_insert] using And.intro ds.symm dis
    · rw [footprint, Finset.biUnion_insert, Finset.union_left_comm, show vertices S ∪ M.biUnion Sym2.toFinset = _ from un, Finset.union_sdiff_of_subset (edge_verts he)]
  · rintro ⟨en,sh,me,ps,pm,dis,un⟩
    have sub : M ⊆ insert e M := Finset.subset_insert ..
    have small := support_erase (Finset.mem_insert_self e M) pm
    rw [Finset.erase_insert en] at small
    have su : footprint M ⊆ footprint (insert e M) := Finset.biUnion_subset_biUnion_of_subset_left _ sub
    refine ⟨sh,sub.trans me,ps,Set.Pairwise.mono (by exact_mod_cast sub) pm,dis.mono_right su,?_⟩
    rw [← un, Finset.union_sdiff_distrib, ← small]
    have ds : Disjoint (vertices S) e.toFinset :=
      dis.mono_right (fun _ h => Finset.mem_biUnion.mpr ⟨_,Finset.mem_insert_self ..,h⟩)
    rw [Finset.sdiff_eq_self_of_disjoint ds]

open scoped Classical

/-- Erasure of the port dimer preserves the entire marked sextet set. -/
theorem portU_eq_vacantCovers {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    usingSide H e = ∑ p ∈ (H.powerset ×ˢ (edges H).powerset).filter
      (fun p => Hole H e p.1 p.2), (X : ℕ[X]) ^ p.1.card := by
  classical
  unfold usingSide
  apply Finset.sum_bij (fun p _ => (p.1,p.2.erase e))
  · rintro ⟨S,M⟩ hp
    obtain ⟨hc,em⟩ := Finset.mem_filter.mp hp
    have h := mem_packed.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr h.1,
      Finset.mem_powerset.mpr ((Finset.erase_subset ..).trans h.2.1)⟩,
      (vacant_iff_insert_port he).mpr ⟨Finset.notMem_erase e M,by simpa [em] using h⟩⟩
  · rintro ⟨S,M⟩ hm ⟨T,N⟩ hn eq
    have h := congrArg (fun p : Finset Cell × Finset Edge => (p.1,insert e p.2)) eq
    simpa only [Finset.insert_erase (Finset.mem_filter.mp hm).2,
      Finset.insert_erase (Finset.mem_filter.mp hn).2] using h
  · rintro ⟨S,M⟩ h
    obtain ⟨en,cc⟩ := (vacant_iff_insert_port he).mp (Finset.mem_filter.mp h).2
    exact ⟨(S,insert e M),Finset.mem_filter.mpr ⟨mem_packed.mpr cc,Finset.mem_insert_self ..⟩,
      by simp [en]⟩
  · intro _ _; rfl

abbrev Tile := Cell ⊕ Edge

def sites : Tile → Finset Vertex
  | .inl a => corners a
  | .inr e => e.toFinset

abbrev covered (s : Finset Tile) := s.biUnion sites
abbrev packs (s : Finset Tile) := (s : Set Tile).PairwiseDisjoint sites

noncomputable def tileWeight : Tile → ℕ[X]
  | .inl _ => X
  | .inr _ => 1

/-- Exact-cover polynomial on an arbitrary specified vertex set and tile pool. -/
noncomputable def packingPoly (A : Finset Tile) (R : Finset Vertex) : ℕ[X] := by
  classical exact ∑ s ∈ A.powerset, if packs s ∧ covered s = R then ∏ t ∈ s, tileWeight t else 0

private theorem sum_union_subsets {α : Type*} [DecidableEq α] {A B : Finset α}
    (dis : Disjoint A B) (f : Finset α → ℕ[X]) :
    ∑ s ∈ (A ∪ B).powerset, f s = ∑ p ∈ A.powerset, ∑ r ∈ B.powerset, f (p ∪ r) := by
  classical
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij (fun (z : Finset α × Finset α) _ => z.1 ∪ z.2)
  · rintro ⟨p,r⟩ hz
    obtain ⟨hp,hr⟩ := Finset.mem_product.mp hz
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hp) (Finset.mem_powerset.mp hr))
  · rintro ⟨p,r⟩ hx ⟨s,t⟩ hy hu
    obtain ⟨hp,hr⟩ := Finset.mem_product.mp hx
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hy
    simp only [Finset.mem_powerset] at hp hr hs ht
    have sep := Finset.disjoint_left.mp dis
    apply Prod.ext <;> ext v <;> have ve := Finset.ext_iff.mp hu v <;> simp only [Finset.mem_union] at ve
    all_goals grind
  · intro u hu
    refine ⟨(u ∩ A,u ∩ B), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    exact (Finset.inter_union_distrib_left ..).symm.trans (Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hu))
  · intro _ _; rfl

private theorem pack_union {p r : Finset Tile} (dis : Disjoint p r) :
    packs (p ∪ r) ↔ packs p ∧ packs r ∧ Disjoint (covered p) (covered r) := by
  rw [packs,Finset.coe_union,Set.pairwiseDisjoint_union]
  simp only [covered,Finset.disjoint_biUnion_left,Finset.disjoint_biUnion_right]
  constructor
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun b hb a ha => cross ha hb (fun eq => Finset.disjoint_left.mp dis ha (eq ▸ hb))⟩
  · rintro ⟨hp,hr,cross⟩
    exact ⟨hp,hr,fun _ ha _ hb _ => cross _ hb _ ha⟩

private theorem boundary_cases {A B I P Q : Finset Vertex}
    (ai : Disjoint A I) (qi : Disjoint Q I) (ip : Disjoint I P)
    (bsub : B ⊆ I ∪ P) (two : P.card = 2) (evI : Even I.card) (evB : Even B.card) :
    (Disjoint A B ∧ A ∪ B = Q ∪ I) ↔
      (A = Q ∧ B = I) ∨ (P ⊆ Q ∧ A = Q \ P ∧ B = I ∪ P) := by
  constructor
  · rintro ⟨ab,un⟩
    have inc : I ⊆ B := by
      intro x hx
      have hx' := Finset.mem_union_right Q hx
      rw [← un] at hx'
      exact (Finset.mem_union.mp hx').resolve_left (fun h => Finset.disjoint_left.mp ai h hx)
    have tail : B \ I ⊆ P := by
      intro x hx
      exact (Finset.mem_union.mp (bsub (Finset.mem_sdiff.mp hx).1)).resolve_left (Finset.mem_sdiff.mp hx).2
    have bc := Finset.card_sdiff_add_card_eq_card inc
    have bound := Finset.card_le_card tail
    obtain ⟨m,hm⟩ := evI
    obtain ⟨n,hn⟩ := evB
    have dich : (B \ I).card = 0 ∨ (B \ I).card = P.card := by omega
    rcases dich with h|h
    · have be : B = I := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)) inc
      subst B
      left
      exact ⟨by
        ext x
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        grind [Finset.disjoint_left],rfl⟩
    · have bp := Finset.eq_of_subset_of_card_le tail h.ge
      have be : B = I ∪ P := by rw [← bp, Finset.union_sdiff_of_subset inc]
      subst B
      right
      have ps : P ⊆ Q := by
        intro x hx
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        grind [Finset.disjoint_left]
      exact ⟨ps,by
        ext x
        have hu := Finset.ext_iff.mp un x
        simp only [Finset.mem_union] at hu
        simp only [Finset.mem_sdiff]
        grind [Finset.disjoint_left],rfl⟩
  · rintro (⟨rfl,rfl⟩|⟨ps,rfl,rfl⟩)
    · exact ⟨qi,rfl⟩
    · refine ⟨Finset.disjoint_union_right.mpr ⟨qi.mono_left Finset.sdiff_subset,Finset.sdiff_disjoint⟩,?_⟩
      ext x
      simp only [Finset.mem_union,Finset.mem_sdiff]
      grind

/-- A child attached through two vertices can supply either both or neither.
The interior vertex count and all tile cardinalities are even. -/
theorem tilePoly_glue {A B : Finset Tile} {I P Q : Finset Vertex}
    (dis : Disjoint A B) (ai : Disjoint (covered A) I) (qi : Disjoint Q I) (ip : Disjoint I P)
    (bsub : covered B ⊆ I ∪ P) (two : P.card = 2) (evI : Even I.card)
    (ev : ∀ t ∈ B, Even (sites t).card) :
    packingPoly (A ∪ B) (Q ∪ I) = packingPoly A Q * packingPoly B I +
      (if P ⊆ Q then packingPoly A (Q \ P) * packingPoly B (I ∪ P) else 0) := by
  classical
  have diff : I ≠ I ∪ P := by
    intro eq
    have hc := Finset.card_union_of_disjoint ip
    rw [← eq,two] at hc
    omega
  unfold packingPoly
  rw [sum_union_subsets dis]
  by_cases pq : P ⊆ Q <;> simp only [pq,ite_true,ite_false,add_zero,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    have pa := Finset.mem_powerset.mp hp
    have rb := Finset.mem_powerset.mp hr
    have pr := (dis.mono pa rb)
    have spanA := Finset.biUnion_subset_biUnion_of_subset_left sites pa
    have spanB := Finset.biUnion_subset_biUnion_of_subset_left sites rb
    simp only [pack_union pr, covered, Finset.union_biUnion, Finset.prod_union pr, ite_zero_mul_ite_zero]
    by_cases pp : packs p <;> by_cases rr : packs r
    all_goals try (simp [pp,rr]; done)
    have evenR : Even (covered r).card := by
      rw [covered,Finset.card_biUnion rr]
      exact Finset.even_sum _ fun t ht => ev t (rb ht)
    have states := boundary_cases (ai.mono_left spanA) qi ip (spanB.trans bsub) two evI evenR
    simp only [pp,rr,true_and]
    simp only [states, pq, true_and, false_and, or_false]
  by_cases c0 : covered p = Q ∧ covered r = I
  · have n1 : ¬ (covered p = Q \ P ∧ covered r = I ∪ P) := fun h => diff (c0.2.symm.trans h.2)
    rw [ite_eq_left (Or.inl c0), ite_eq_left c0, ite_eq_right n1, add_zero]
  · simp only [or_iff_right c0, ite_eq_right c0, zero_add]

theorem covered_disjSum (S : Finset Cell) (M : Finset Edge) :
    covered (S.disjSum M) = vertices S ∪ footprint M := by
  ext v
  simp only [covered,corners,vertices,footprint,Finset.mem_biUnion,Finset.mem_union,Sum.exists,
    Finset.inl_mem_disjSum,Finset.inr_mem_disjSum,sites]

private theorem packs_disjSum (S : Finset Cell) (M : Finset Edge) :
    packs (S.disjSum M) ↔ (S : Set Cell).PairwiseDisjoint corners ∧
      (M : Set Edge).PairwiseDisjoint Sym2.toFinset ∧ Disjoint (vertices S) (footprint M) := by
  have cross : Disjoint (vertices S) (footprint M) ↔ ∀ a ∈ S, ∀ e ∈ M, Disjoint (corners a) e.toFinset := by
    rw [vertices,Finset.disjoint_biUnion_left]
    simp only [corners,footprint,Finset.disjoint_biUnion_right]
  rw [cross]
  constructor
  · intro pw
    refine ⟨fun a ha b hb ne => pw (Finset.inl_mem_disjSum.mpr ha) (Finset.inl_mem_disjSum.mpr hb)
      (fun eq => ne (Sum.inl.inj eq)),fun a ha b hb ne => pw (Finset.inr_mem_disjSum.mpr ha)
      (Finset.inr_mem_disjSum.mpr hb) (fun eq => ne (Sum.inr.inj eq)),?_⟩
    exact fun a ha e he => pw (Finset.inl_mem_disjSum.mpr ha) (Finset.inr_mem_disjSum.mpr he) (by simp)
  · rintro ⟨ps,pm,d⟩ (a|e) ha (b|f) hb ne
    · exact ps (Finset.inl_mem_disjSum.mp ha) (Finset.inl_mem_disjSum.mp hb) (fun eq => ne (congrArg _ eq))
    · exact d _ (Finset.inl_mem_disjSum.mp ha) _ (Finset.inr_mem_disjSum.mp hb)
    · exact (d _ (Finset.inl_mem_disjSum.mp hb) _ (Finset.inr_mem_disjSum.mp ha)).symm
    · exact pm (Finset.inr_mem_disjSum.mp ha) (Finset.inr_mem_disjSum.mp hb) (fun eq => ne (congrArg _ eq))

private noncomputable def pairPackings (H : Finset Cell) (E : Finset Edge) (R : Finset Vertex) :
    Finset (Finset Cell × Finset Edge) := by
  classical
  exact (H.powerset ×ˢ E.powerset).filter fun p =>
    packs (p.1.disjSum p.2) ∧ covered (p.1.disjSum p.2) = R

private theorem mem_config {H E R S M} : (S,M) ∈ pairPackings H E R ↔
    S ⊆ H ∧ M ⊆ E ∧
    (S : Set Cell).PairwiseDisjoint corners ∧ (M : Set Edge).PairwiseDisjoint Sym2.toFinset ∧
    Disjoint (vertices S) (footprint M) ∧ vertices S ∪ footprint M = R := by
  classical
  simp [pairPackings,packs_disjSum,covered_disjSum,and_assoc]

private theorem config_poly (H : Finset Cell) (E : Finset Edge) (R : Finset Vertex) :
    (∑ p ∈ pairPackings H E R, (X : ℕ[X])^p.1.card) = packingPoly (H.disjSum E) R := by
  classical
  unfold packingPoly
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (p : Finset Cell × Finset Edge) _ => p.1.disjSum p.2)
  · rintro ⟨S,M⟩ h
    obtain ⟨dom,attrs⟩ := Finset.mem_filter.mp h
    obtain ⟨hs,hm⟩ := Finset.mem_product.mp dom
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.disjSum_mono
      (Finset.mem_powerset.mp hs) (Finset.mem_powerset.mp hm)),attrs⟩
  · rintro ⟨S,M⟩ _ ⟨T,N⟩ _ eq
    obtain ⟨rfl,rfl⟩ := Finset.disjSum_inj.mp eq
    rfl
  · intro t ht
    obtain ⟨hs,attr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hl,hr⟩ := Finset.subset_disjSum.mp (Finset.mem_powerset.mp hs)
    exact ⟨(t.toLeft,t.toRight),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hl,Finset.mem_powerset.mpr hr⟩,
       by simpa only [Finset.toLeft_disjSum_toRight] using attr⟩,Finset.toLeft_disjSum_toRight⟩
  · rintro ⟨S,M⟩ _
    simp [Finset.prod_disjSum,tileWeight]

def tilesAwayFrom (H : Finset Cell) (e : Edge) := H.disjSum ((edges H).erase e)

theorem avoid_packing (H : Finset Cell) (e : Edge) :
    avoidingSide H e = packingPoly (tilesAwayFrom H e) (vertices H) := by
  rw [tilesAwayFrom, ← config_poly,avoidingSide]
  congr 1
  ext ⟨S,M⟩
  simp only [Finset.mem_filter,mem_packed,PacksRegion,mem_config,Finset.subset_erase]
  tauto

theorem use_packing {H : Finset Cell} {e : Edge} (he : e ∈ edges H) :
    usingSide H e = packingPoly (tilesAwayFrom H e) (vertices H \ e.toFinset) := by
  rw [portU_eq_vacantCovers he,tilesAwayFrom,← config_poly]
  congr 1
  ext ⟨S,M⟩
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_powerset,mem_config,Finset.subset_erase]
  have en (h : Hole H e S M) := ((vacant_iff_insert_port he).mp h).1
  unfold Hole PacksRegion at en ⊢
  tauto


end FormalChemResearch.ZZ.Blocks
