import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Relabel

/-! Exhaustion by ordered adjacency bits. An internal node makes one
membership decision. A whole subtree can be discarded if it has a closed
cut, exceeds the budget, or a relabelling of its *mandatory* arcs already
outweighs all its *possible* arcs together. -/

open Finset Relation
namespace FancherHorowitz.FixedWDAndSI1.N5

abbrev V := Fin 5
abbrev Edge := V × V
abbrev Graph := V → V → Prop

def graph (E : List Edge) (a b : V) : Prop := (a,b) ∈ E
instance (E : List Edge) : DecidableRel (graph E) := fun a b =>
  inferInstanceAs (Decidable ((a,b) ∈ E))

def arcs (G : Graph) [DecidableRel G] : Finset Edge := univ.filter fun e => G e.1 e.2

def weight (e : Edge) : Nat := 2 ^ (24 - (5 * e.1.val + e.2.val))

def act (p : V → V) (e : Edge) : Edge := (p e.1, p e.2)

def Canonical (E : Finset Edge) : Prop :=
  ∀ p : Equiv.Perm V, ∑ a ∈ E, weight (act p a) ≤ ∑ a ∈ E, weight a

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

def slots : List Edge :=
  [(0,1),(0,2),(0,3),(0,4),(1,0),(1,2),(1,3),(1,4),(2,0),(2,1),
   (2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,0),(4,1),(4,2),(4,3)]

def digit (n : Nat) (i : V) : V := ⟨n / 5 ^ i.val % 5, Nat.mod_lt _ (by decide)⟩

inductive Cover where
  | branch (skip take : Cover)
  | full
  | larger (p inv : Nat)
  | cut (a b : V) (s : List V)
  | keep (es : List Edge)

def Cover.reps : Cover → List (List Edge)
  | .branch l r => l.reps ++ r.reps
  | .keep es => [es]
  | _ => []

def Cover.check : Cover → List Edge → List Edge → Bool
  | .branch l r, es, x :: xs => l.check es xs && r.check (x :: es) xs
  | .branch _ _, _, [] => false
  | .full, es, _ => 8 < es.length
  | .larger p q, es, xs =>
      (decide (∀ i : V, digit q (digit p i) = i)) &&
      decide (((es ++ xs).map weight).sum < (es.map fun a => weight (act (digit p) a)).sum)
  | .cut a b s, es, xs => (s.contains a && !(s.contains b)) &&
      (es ++ xs).all fun e => !(s.contains e.1) || s.contains e.2
  | .keep l, es, xs => xs.isEmpty && es == l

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

end FancherHorowitz.FixedWDAndSI1.N5
