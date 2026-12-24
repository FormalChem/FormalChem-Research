import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Enumeration

/-! Count the labelled graphs in the classification by the equal fibres
of the relabelling maps. The predicates refer directly to arc sets. -/

open Finset Relation
namespace FancherHorowitz.FixedWDAndSI1.N5

def rename (p : Perm5) (S : Finset Edge) := S.image (act p)
def orbit (es : List Edge) := univ.image fun p : Perm5 => rename p es.toFinset

def admissible (S : Finset Edge) : Prop :=
  S.card ≤ 8 ∧ (∀ i, (i,i) ∉ S) ∧ ∀ i j, ReflTransGen (fun a b => (a,b) ∈ S) i j

noncomputable def labelled : Finset (Finset Edge) := by
  classical
  exact univ.filter admissible

theorem rename_comp (p q : Perm5) (S : Finset Edge) :
    rename p (rename q S) = rename (q.trans p) S := by
  rw [rename, rename, image_image]
  rfl

theorem rename_inv (p : Perm5) (S : Finset Edge) : rename p.symm (rename p S) = S := by
  rw [rename_comp]
  simp [rename, show act id = id by rfl]

theorem act_inj (p : Perm5) : Function.Injective (act p) := by
  exact (Equiv.prodCongr p p).injective

theorem mem_rename (p : Perm5) (S : Finset Edge) (a b : V) :
    (a,b) ∈ rename p S ↔ (p.symm a,p.symm b) ∈ S := by
  rw [rename, mem_image]
  constructor
  · rintro ⟨⟨i,j⟩,h,he⟩
    change (p i,p j) = (a,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa using h
  · exact fun h => ⟨_,h,by simp [act]⟩

private theorem reach_path (es : List Edge) (b : V) (n : ℕ) (a : V) (h : reach es b n a) :
    ReflTransGen (graph es) a b := by
  induction n generalizing a with
  | zero => simp [reach] at h; exact h ▸ .refl
  | succ n ih =>
    simp only [reach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with rfl | ⟨⟨i,j⟩,he,rfl,hj⟩
    · exact .refl
    exact ReflTransGen.head he (ih _ hj)

private theorem representative {es : List Edge} (h : es ∈ catalogue) :
    es.Nodup ∧ es.length ≤ 8 ∧ (∀ i, ¬ graph es i i) ∧ ∀ a b, ReflTransGen (graph es) a b := by
  have hv := List.all_eq_true.mp all_valid es h
  simp only [validRep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hv
  exact ⟨hv.1.1.1,hv.1.1.2,fun i hi => hv.1.2 (i,i) hi rfl,fun a b =>
    (reach_path _ _ _ _ (hv.2 a).1).trans (reach_path _ _ _ _ (hv.2 b).2)⟩

theorem union_orbits : labelled = catalogue.toFinset.biUnion orbit := by
  classical
  ext S
  rw [labelled, mem_filter, and_iff_right (mem_univ _), mem_biUnion]
  constructor
  · rintro ⟨hn,hl,hc⟩
    let G : Graph := fun a b => (a,b) ∈ S
    let _ : DecidableRel G := fun a b => inferInstanceAs (Decidable ((a,b) ∈ S))
    have he : arcs G = S := by ext; simp [arcs,G]
    obtain ⟨p,es,hm,hg⟩ := census.exhaust checked G hl hc (by rw [he]; exact hn)
    rw [extracted] at hm
    refine ⟨es,List.mem_toFinset.mpr hm,mem_image.mpr ⟨p.symm,mem_univ _,?_⟩⟩
    ext ⟨a,b⟩
    rw [mem_rename, List.mem_toFinset, Equiv.symm_symm]
    change graph es (p a) (p b) ↔ _
    rw [← hg]
    simp [reindex,G]
  · rintro ⟨es,h,ho⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp ho
    obtain ⟨hd,hn,hl,hc⟩ := representative (List.mem_toFinset.mp h)
    refine ⟨?_,fun i hi => hl (p.symm i) (List.mem_toFinset.mp ((mem_rename p _ _ _).mp hi)),?_⟩
    · rw [rename, card_image_of_injective _ (act_inj p), List.toFinset_card_of_nodup hd]
      exact hn
    have hr : (fun a b => (a,b) ∈ rename p es.toFinset) = reindex p (graph es) := by
      funext a b
      exact propext ((mem_rename p _ _ _).trans List.mem_toFinset)
    rw [hr]
    exact connected_map p hc

private theorem score_image {es : List Edge} (h : es ∈ catalogue) (p : Perm5) :
    permScore es p = ∑ a ∈ rename p es.toFinset, weight a := by
  rw [rename, sum_image (act_inj p).injOn, List.sum_toFinset _ (representative h).1]
  rfl

private theorem maximal_iff {es : List Edge} (h : es ∈ catalogue) (p : Perm5) :
    permScore es p ≤ scoreOf es ∧ (permScore es p = scoreOf es ↔ rename p es.toFinset = es.toFinset) := by
  have hp : p ∈ permutations := List.mem_toFinset.mp (by rw [perms_all]; exact mem_univ _)
  have hmax := List.all_eq_true.mp (List.all_eq_true.mp all_maximal es h) p hp
  have eq (he : rename p es.toFinset = es.toFinset) : permScore es p = scoreOf es := by
    rw [score_image h, he, List.sum_toFinset _ (representative h).1]
    rfl
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_eq_mem] at hmax
  rcases hmax with ht | ht
  · exact ⟨ht.le,fun he => (ht.ne he).elim,eq⟩
  have hs : rename p es.toFinset = es.toFinset := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun a ha => List.mem_toFinset.mpr
        (ht _ (List.mem_toFinset.mp ha))
    rw [rename, card_image_of_injective _ (act_inj p)]
  exact ⟨(eq hs).le,fun _ => hs,eq⟩

theorem orbit_disjoint : (catalogue.toFinset : Set (List Edge)).PairwiseDisjoint orbit := by
  have hle {es fs : List Edge} (he : es ∈ catalogue) (hf : fs ∈ catalogue)
      (p q : Perm5) (h : rename p es.toFinset = rename q fs.toFinset) :
      scoreOf es ≤ scoreOf fs := by
    have hz := congrArg (rename p.symm) h
    rw [rename_inv, rename_comp] at hz
    have hm := (maximal_iff hf (q.trans p.symm)).1
    rw [score_image hf, ← hz, List.sum_toFinset _ (representative he).1] at hm
    exact hm
  intro es he fs hf hn
  apply disjoint_left.mpr
  intro S ha hb
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  obtain ⟨q,_,hq⟩ := mem_image.mp hb
  have a := List.mem_toFinset.mp he
  have b := List.mem_toFinset.mp hf
  exact hn (List.inj_on_of_nodup_map ordered a b
    (le_antisymm (hle a b p q hq.symm) (hle b a q p hq)))

private theorem orbit_card {es : List Edge} (he : es ∈ catalogue) :
    (orbit es).card = sizeOfOrbit es := by
  let F (p : Perm5) := rename p es.toFinset
  let L := permutations.filter fun p => permScore es p == scoreOf es
  have hL (p) : p ∈ L.toFinset ↔ F p = es.toFinset := by
    rw [List.toFinset_filter, perms_all, mem_filter, and_iff_right (mem_univ _), beq_iff_eq]
    exact (maximal_iff he p).2
  have hcard (S) (h : S ∈ orbit es) : (univ.filter (fun p => F p = S)).card = L.length := by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    rw [← List.toFinset_card_of_nodup (perms_nodup.filter _)]
    apply card_nbij' (fun p : Perm5 => p.trans q.symm) (fun p : Perm5 => p.trans q)
    · intro p hp
      rw [mem_coe, hL]
      have ht := congrArg (rename q.symm) (mem_filter.mp hp).2
      unfold F at ht ⊢
      rw [rename_comp, rename_inv] at ht
      exact ht
    · intro p hp
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have ht := congrArg (rename q) ((hL p).mp hp)
      unfold F at ht ⊢
      rw [rename_comp] at ht
      exact ht
    · intro p _
      ext i
      simp
    · intro p _
      ext i
      simp
  have htot : (univ : Finset Perm5).card = (orbit es).card * L.length := by
    rw [card_eq_sum_card_fiberwise (f := F) (t := orbit es)
      (fun p hp => mem_image.mpr ⟨p,hp,rfl⟩), sum_congr rfl hcard, sum_const, smul_eq_mul]
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, show Nat.factorial 5 = 120 by decide] at htot
  have hpos : 0 < L.length := Nat.pos_of_ne_zero fun h => by simp [h] at htot
  change _ = 120 / L.length
  rw [htot, Nat.mul_div_cancel _ hpos]

theorem labelled_count : labelled.card = 34059 := by
  rw [union_orbits, card_biUnion orbit_disjoint]
  refine Eq.trans (sum_congr rfl (fun _ h => orbit_card (List.mem_toFinset.mp h))) ?_
  rw [List.sum_toFinset _ (List.Nodup.of_map scoreOf ordered), sum_sizes]

theorem orbit_counts : catalogue.length = 306 ∧ excluded.length = 10 ∧ eligible.length = 62 := by
  decide +kernel

end FancherHorowitz.FixedWDAndSI1.N5
