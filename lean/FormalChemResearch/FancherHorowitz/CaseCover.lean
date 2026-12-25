module

public import FormalChemResearch.FancherHorowitz.MatrixFlow
public import FormalChemResearch.FancherHorowitz.Minor

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
open Finset Relation
abbrev V := Fin 5
abbrev Edge := V × V
abbrev Graph := V → V → Prop
instance (g : Graph) [DecidableRel g] (p : Equiv.Perm V) : DecidableRel (reindex p g) :=
  fun i j => inferInstanceAs (Decidable (g (p.symm i) (p.symm j)))
def graph (xs : List Edge) : Graph := fun i j => (i,j) ∈ xs
instance (xs : List Edge) : DecidableRel (graph xs) := by unfold graph; infer_instance
def arcs (g : Graph) [DecidableRel g] := Finset.filter (fun a : Edge => g a.fst a.snd) univ
def weight : Edge → ℕ := fun a => 2 ^ (24 - (5*a.fst.val + a.snd.val))
def act (p : V → V) : Edge → Edge := Prod.map p p
def Canonical (s : Finset Edge) :=
  ∀ p : Equiv.Perm V, s.sum (fun a => weight (act p a)) ≤ s.sum weight

theorem maximize (G : Graph) [DecidableRel G] :
    ∃ p : Equiv.Perm V, Canonical (arcs (reindex p G)) ∧
      (arcs (reindex p G)).card = (arcs G).card := by
  let f (p : Equiv.Perm V) := ∑ a ∈ arcs G, weight (act p a)
  obtain ⟨p, _, hp⟩ := univ.exists_max_image f ⟨Equiv.refl _, mem_univ _⟩
  have h (a : Edge) : a ∈ arcs G ↔ (Equiv.prodCongr p p) a ∈ arcs (reindex p G) := by
    unfold arcs
    rw [mem_filter, mem_filter]
    simp [reindex]
  refine ⟨p, fun q => ?_, (card_equiv (Equiv.prodCongr p p) h).symm⟩
  exact (sum_equiv (Equiv.prodCongr p p) h (fun _ _ => rfl) :
    f (p.trans q) = ∑ a ∈ arcs (reindex p G), weight (act q a)).symm.le.trans
      ((hp (p.trans q) (mem_univ _)).trans_eq (sum_equiv (Equiv.prodCongr p p) h (fun _ _ => rfl)))

def slots : List Edge := (List.finRange 5).flatMap fun i =>
  ((List.finRange 5).erase i).map (i,·)
def digit (n : Nat) := fun i : V => Fin.ofNat 5 (n / 5^i.val)

inductive Cover
  | branch : Cover → Cover → Cover
  | full : Cover
  | larger : Nat → Nat → Cover
  | cut : V → V → List V → Cover
  | keep : List Edge → Cover

def Cover.reps (t : Cover) : List (List Edge) :=
  match t with
  | .keep x => [x]
  | .branch a b => a.reps ++ b.reps
  | _ => []

def Cover.check (t : Cover) (lo todo : List Edge) : Bool :=
  match t with
  | .full => decide (8 < lo.length)
  | .larger k l =>
    decide (∀ i, digit l (digit k i) = i) &&
    decide (((lo ++ todo).map weight).sum < (lo.map (fun e => weight (act (digit k) e))).sum)
  | .cut x y c => (c.contains x && !c.contains y) &&
    (lo ++ todo).all (fun a => !c.contains a.fst || c.contains a.snd)
  | .keep xs => todo.isEmpty && lo == xs
  | .branch a b => match todo with
    | [] => false
    | x :: rest => a.check lo rest && b.check (x :: lo) rest

private theorem sum_upper (E : Finset Edge) (l : List Edge)
    (h : E ⊆ l.toFinset) : ∑ a ∈ E, weight a ≤ (l.map weight).sum := by
  refine (sum_le_sum_of_subset h).trans ?_
  clear h
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [List.toFinset_cons, insert_eq_of_mem (List.mem_toFinset.mpr hx),
        List.map_cons, List.sum_cons]
      omega
    · simpa [hx] using Nat.add_le_add_left ih (weight x)

theorem Cover.sound (G : Graph) [DecidableRel G] (hc : ∀ i j, ReflTransGen G i j)
    (hm : Canonical (arcs G)) (hs : (arcs G).card ≤ 8)
    (t : Cover) (es xs : List Edge) (hn : (es ++ xs).Nodup)
    (lo : es.toFinset ⊆ arcs G) (hi : arcs G ⊆ (es ++ xs).toFinset)
    (h : t.check es xs) : ∃ l ∈ t.reps, G = graph l := by
  induction t generalizing es xs with
  | full =>
    have hh := card_le_card lo
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp hn).1] at hh
    simp [check] at h
    omega
  | larger p q =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    let σ := Equiv.ofBijective (digit p)
      (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (g := digit q) h.1))
    have hle := (sum_le_sum_of_subset (f := fun a => weight (act σ a)) lo).trans
      ((hm σ).trans (sum_upper _ _ hi))
    rw [List.sum_toFinset _ (List.nodup_append.mp hn).1] at hle
    exact (h.2.not_ge hle).elim
  | cut a b s =>
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true] at h
    have hh (i j : V) (hij : ReflTransGen G i j) : i ∈ s → j ∈ s := by
      induction hij with
      | refl => exact id
      | @tail x y _ he ih =>
        intro h0
        have hxy := h.2 (x,y) (List.mem_toFinset.mp (hi (mem_filter.mpr ⟨mem_univ _, he⟩)))
        exact hxy.resolve_left (by simpa using ih h0)
    have := hh _ _ (hc a b) h.1.1
    simpa [this] using h.1.2
  | keep l =>
    simp [check] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.append_nil] at hi
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    funext a b
    exact propext (by simpa [arcs, graph] using
      (show (a,b) ∈ arcs G ↔ (a,b) ∈ es.toFinset from ⟨fun h => hi h, fun h => lo h⟩))
  | branch l r il ir =>
    cases xs with
    | nil => simp [check] at h
    | cons x xs =>
      simp only [check, Bool.and_eq_true] at h
      rw [List.nodup_append] at hn
      have hdis : x ∉ es ∧ ∀ a ∈ es, ∀ b ∈ xs, a ≠ b := ⟨fun hx => hn.2.2 x hx x (by simp) rfl, fun a ha b hb => hn.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      by_cases hx : x ∈ arcs G
      · have hn' : ((x :: es) ++ xs).Nodup := by
          rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
          exact ⟨not_or.mpr ⟨hdis.1, (List.nodup_cons.mp hn.2.1).1⟩,
            hn.1, (List.nodup_cons.mp hn.2.1).2, hdis.2⟩
        obtain ⟨a,ha,he⟩ := ir _ _ hn' (by rw [List.toFinset_cons]; exact insert_subset hx lo)
          (by simpa [insert_union, union_insert] using hi) h.2
        exact ⟨a, List.mem_append_right _ ha, he⟩
      · have hn' := List.nodup_append.mpr ⟨hn.1, (List.nodup_cons.mp hn.2.1).2, hdis.2⟩
        have hi' : arcs G ⊆ (es ++ xs).toFinset := by
          intro y hy
          have hmem := hi hy
          have hne : y ≠ x := by rintro rfl; contradiction
          simpa [hne] using hmem
        obtain ⟨a,ha,he⟩ := il _ _ hn' lo hi' h.1
        exact ⟨a, List.mem_append_left _ ha, he⟩

theorem Cover.exhaust (t : Cover) (ht : t.check [] slots)
    (G : Graph) [DecidableRel G] (hl : ∀ i, ¬ G i i)
    (hc : ∀ i j, ReflTransGen G i j) (hs : (arcs G).card ≤ 8) :
    ∃ p : Equiv.Perm V, ∃ l ∈ t.reps, reindex p G = graph l := by
  obtain ⟨p, hm, he⟩ := maximize G
  refine ⟨p, t.sound _ (connected_map p hc) hm (he.trans_le hs) [] slots
    (by decide +kernel) (by simp) ?_ ht⟩
  have hh : ∀ a b : V, a ≠ b → (a,b) ∈ slots := by decide +kernel
  rintro ⟨a,b⟩ h
  exact List.mem_toFinset.mpr (hh a b (by rintro rfl; exact hl _ (mem_filter.mp h).2))

def nbr (g : Graph) [DecidableRel g] := fun i => Finset.filter (fun j => g i j ∨ g j i) univ
def large (g : Graph) [DecidableRel g] := Finset.filter (fun i => 3 ≤ (nbr g i).card) univ

theorem large_reindex (G : Graph) [DecidableRel G] (p : Equiv.Perm V) :
    (large (reindex p G)).card = (large G).card := by
  apply card_equiv p.symm
  intro i
  have h : (nbr (reindex p G) i).card = (nbr G (p.symm i)).card := by
    apply card_equiv p.symm
    intro j
    unfold nbr
    rw [mem_filter, mem_filter]
    simp [reindex]
  unfold large
  rw [mem_filter, mem_filter, h]
  simp

theorem four_large (G : Graph) [DecidableRel G] (h : HasK4Minor (underlyingUndir G)) :
    4 ≤ (large G).card := by
  obtain ⟨B, _, hd, hc, he⟩ := h
  have same {i j} {a : V} (h₁ : a ∈ B i) (h₂ : a ∈ B j) : i = j :=
    by_contra fun hn => disjoint_left.mp (hd hn) h₁ h₂
  have hit (i : Fin 4) : ∃ a ∈ B i, a ∈ large G := by
    let S := B i
    let P (a : V) := nbr G a \ S
    have many : 3 ≤ (S.biUnion P).card := by
      let J := univ.erase i
      have hp (j : ↥J) : ∃ b ∈ B j, b ∈ S.biUnion P := by
        have hji := (mem_erase.mp j.property).1
        obtain ⟨a, ha, b, hb, hab⟩ := he i j (Ne.symm hji)
        exact ⟨b, hb, mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,hab.2⟩,fun h' => hji (same hb h')⟩⟩⟩
      choose f hf hf' using hp
      have hi : Function.Injective f := fun a b hab =>
        Subtype.ext (same (hf a) (hab.symm ▸ hf b : f a ∈ B b))
      have hle := card_le_card (show univ.image f ⊆ S.biUnion P from
        image_subset_iff.mpr fun j _ => hf' j)
      rw [card_image_of_injective _ hi] at hle
      simpa [J] using hle
    have small : S.card ≤ 2 := by
      have hsub : S.biUnion P ⊆ univ \ S := by
        intro a ha
        obtain ⟨b,_,hb⟩ := mem_biUnion.mp ha
        exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hb).2⟩
      have hle := many.trans (card_le_card hsub)
      have ht := card_sdiff_add_card_eq_card (subset_univ S)
      simp at ht
      omega
    by_contra! hn
    have hdeg (a) (ha : a ∈ S) : (nbr G a).card ≤ 2 :=
      Nat.le_of_lt_succ (lt_of_not_ge fun hl => hn a ha (mem_filter.mpr ⟨mem_univ _, hl⟩))
    have le := many.trans card_biUnion_le
    by_cases two : 1 < S.card
    · have hone (a : V) (ha : a ∈ S) : (P a).card ≤ 1 := by
        obtain ⟨b,hb,hba⟩ := exists_mem_ne two a
        obtain ⟨c,⟨_,hc',he'⟩,_⟩ := (hc i a ha b hb).cases_head.resolve_left (Ne.symm hba)
        have hlt := card_lt_card (show P a ⊂ nbr G a from
          ⟨sdiff_subset, fun hh => (mem_sdiff.mp
            (hh (mem_filter.mpr ⟨mem_univ c,he'.2⟩))).2 hc'⟩)
        exact Nat.le_of_lt_succ (hlt.trans_le (hdeg a ha))
      have hle := le.trans (sum_le_sum hone)
      simp at hle
      omega
    · have hle := le.trans (sum_le_sum fun a ha =>
        (card_le_card (show P a ⊆ nbr G a from sdiff_subset)).trans (hdeg a ha))
      simp at hle
      omega
  choose f hf hf' using hit
  have hi : Function.Injective f := fun i j hij => same (hf i) (hij.symm ▸ hf j : f i ∈ B j)
  have hle := card_le_card (show univ.image f ⊆ large G from image_subset_iff.mpr fun j _ => hf' j)
  simpa [card_image_of_injective _ hi] using hle

noncomputable section
private def extend (s : Finset Edge) (x : ↥s → ℝ) :=
  fun i j => if h : (i,j) ∈ s then x ⟨_,h⟩ else 0
private def divRow (z : V → V → ℝ) := fun i => (∑ j, z i j) - ∑ j, z j i
private def rowsOn (s : Finset Edge) (A B : Finset V) (v : V → ℝ) :
    (↥s → ℝ) →ₗ[ℝ] ((↥A → ℝ) × (↥B → ℝ)) where
  toFun x := (fun a => divRow (extend s x) a.val,fun b => drift v (extend s x) b.val)

  map_add' x y := by
    have he (i j) : extend s (x + y) i j = extend s x i j + extend s y i j := by
      unfold extend
      split <;> simp
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, divRow,
      drift, he, add_mul, sum_add_distrib]
    ring
  map_smul' c x := by
    have he (i j) : extend s (c • x) i j = c * extend s x i j := by
      unfold extend
      split <;> simp
    ext i <;> simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, divRow, drift, he, mul_assoc, ← mul_sum, ← mul_sub]

private theorem vanishes (f : V → ℝ) (r : V) (h : ∑ a, f a = 0)
    (he : ∀ i, i ≠ r → f i = 0) (i) : f i = 0 := by
  by_cases hi : i = r
  · rw [sum_eq_single r (fun a _ ha => he a ha) (by simp)] at h
    exact hi ▸ h
  exact he i hi

theorem rank_obstruction (s : Finset Edge) (A B : Finset V) (r : V)
    (hs : ∀ e ∈ s, e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ∈ B)
    (hc : (A.erase r).card + (B.erase r).card < s.card)
    (v : V → ℝ) (p : V → V → ℝ) (hp : ∀ e ∈ s, 0 < p e.1 e.2) :
    ¬ IndependentMatrix v p := by
  intro hi
  let L := rowsOn s (A.erase r) (B.erase r) v
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    let z := extend s x
    have outside (a b) (h : (a,b) ∉ s) : z a b = 0 := by simp [z, extend, h]
    have hb (a) : divRow z a = 0 := by
      refine vanishes _ r ?_ (fun i hir => ?_) a
      · simp only [divRow, sum_sub_distrib, sub_eq_zero]
        exact sum_comm
      by_cases h : i ∈ A
      · exact congrFun (congrArg Prod.fst hx) ⟨i,mem_erase.mpr ⟨hir,h⟩⟩
      unfold divRow
      rw [sum_eq_zero (fun j _ => outside i j (fun hj => h (hs _ hj).1)),
        sum_eq_zero (fun j _ => outside j i (fun hj => h (hs _ hj).2.1)), sub_self]
    have hu (a) : drift v z a = 0 := by
      refine vanishes _ r ?_ (fun i hir => ?_) a
      · simp only [drift, mul_sub, sum_sub_distrib, sub_eq_zero]
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, sub_eq_zero.mp (hb i)]
      by_cases h : i ∈ B
      · exact congrFun (congrArg Prod.snd hx) ⟨i,mem_erase.mpr ⟨hir,h⟩⟩
      exact sum_eq_zero fun j _ => by rw [outside i j (fun hj => h (hs _ hj).2.2), zero_mul]
    have hz := hi z (fun i j hij => outside i j (fun hj =>
      hij (mem_filter.mpr ⟨mem_univ _,hp _ hj⟩))) (fun a => sub_eq_zero.mp (hb a)) hu
    funext e
    simpa [z, extend, e.property] using congrFun (congrFun hz e.val.1) e.val.2
  have hle := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi, Module.finrank_prod, Fintype.card_coe] at hle
  exact hc.not_ge hle

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
