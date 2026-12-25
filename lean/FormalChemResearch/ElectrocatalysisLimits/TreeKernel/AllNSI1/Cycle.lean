/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: cycle structure and acyclic preference digraphs.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.Dominant

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1

open Function Finset
universe u
variable {V : Type u} {p q : V → V} {r x y z : V}

def Reach (p : V → V) (x y : V) : Prop := ∃ n : ℕ, p^[n] x = y

theorem Reach.refl : Reach p x x := ⟨0, rfl⟩
theorem Reach.step : Reach p x (p x) := ⟨1, rfl⟩
theorem Reach.trans (h : Reach p x y) (g : Reach p y z) : Reach p x z := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  exact ⟨j+i, iterate_add_apply ..⟩

theorem Reach.tail (h : Reach p x y) (hne : x ≠ y) : Reach p (p x) y := by
  obtain ⟨_|n, hn⟩ := h
  · exact (hne hn).elim
  exact ⟨n, hn⟩

theorem Reach.back (h : Reach p x y) {A : V → Prop} (hy : A y)
    (hs : ∀ v, A (p v) → A v) : A x := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing x with
  | zero => exact hy
  | succ n ih => exact hs _ (ih hy)

theorem Reach.forward (h : Reach p x y) {A : V → Prop} (hx : A x)
    (hs : ∀ v, A v → A (p v)) : A y := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact hs _ ih

structure Tree (r : V) (p : V → V) : Prop where
  fixed : p r = r
  path : ∀ x, Reach p x r

theorem Tree.only (h : Tree r p) (he : p x = x) : x = r := by
  obtain ⟨n, hn⟩ := h.path x
  exact (iterate_fixed he n).symm.trans hn

theorem Tree.anti (h : Tree r p) (a : Reach p x y) (b : Reach p y x) : x = y := by
  by_contra he
  have t := (a.tail he).trans b
  have hrev : Reach p r x := by
    apply (h.path x).forward (A := fun z => Reach p z x) .refl
    intro z hz
    by_cases e : z = x
    · subst z; exact t
    exact hz.tail e
  obtain ⟨k, hk⟩ := hrev
  have ex := (iterate_fixed h.fixed k).symm.trans hk
  obtain ⟨j, hj⟩ := a
  rw [← ex, iterate_fixed h.fixed] at hj
  exact he (ex.symm.trans hj)

def RowsTree (P : V → V → V) := ∀ r, Tree r (P r)

variable [DecidableEq V]
def mix (S : Finset V) (p q : V → V) (x : V) := if x ∈ S then q x else p x

/-- The index permutation acts transitively. A singleton orbit or empty column set
can only give the identity exchange, so no lower bounds are needed. -/
def CSF (P : V → V → V) : Prop :=
  ∀ (I : Type u) [Fintype I] (a : I → V), Injective a →
    ∀ (e : Equiv.Perm I), (∀ i j, Reach e i j) →
    ∀ S : Finset V, (∀ i, a i ∉ S) →
    (∀ i, Tree (a (e i)) (mix S (P (a (e i))) (P (a i)))) →
    ∀ i x, x ∈ S → P (a i) x = P (a (e i)) x

def PairFree (P : V → V → V) : Prop :=
  ∀ r s (S : Finset V), r ∉ S → s ∉ S →
    Tree r (mix S (P r) (P s)) → Tree s (mix S (P s) (P r)) →
    ∀ x ∈ S, P r x = P s x

variable {P : V → V → V}
theorem CSF.pair (h : CSF P) : PairFree P := by
  intro r s S hr hs h₁ h₂ x hx
  by_cases he : r = s
  · rw [he]
  let a : ULift.{u} Bool → V := fun b => if b.down then s else r
  let e : Equiv.Perm (ULift.{u} Bool) :=
    ⟨fun b => ⟨!b.down⟩, fun b => ⟨!b.down⟩, by rintro ⟨_|_⟩ <;> rfl, by rintro ⟨_|_⟩ <;> rfl⟩
  have ha : Injective a := by
    rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [a, he, Ne.symm he]
  have hc : ∀ i j, Reach e i j := by
    rintro ⟨_|_⟩ ⟨_|_⟩
    · exact .refl
    · exact .step
    · exact .step
    · exact .refl
  exact h _ a ha e hc S (by rintro ⟨_|_⟩; exact hr; exact hs)
    (by rintro ⟨_|_⟩; exact h₂; exact h₁) ⟨false⟩ x hx

def Arc (P : V → V → V) (x y : V) : Prop := ∃ r, x ≠ r ∧ P r x = y

/-- A row using x → y can redirect x to the supported neighbor z without
creating a cycle. Since z is a neighbor, z ≠ x for a family of trees. -/
def Prefers (P : V → V → V) (x y z : V) : Prop :=
  y ≠ z ∧ Arc P x z ∧ ∃ r, x ≠ r ∧ P r x = y ∧ ¬ Reach (P r) z x

/-- Every nonempty induced subrelation has a source. -/
def Acyclic (R : V → V → Prop) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, ∀ w ∈ S, ¬ R w v

structure Cycle (V : Type u) [DecidableEq V] where
  c : Finset V
  f : V → V
  ne : c.Nonempty
  closed : ∀ x ∈ c, f x ∈ c
  moves : ∀ x ∈ c, f x ≠ x
  orbit : ∀ x ∈ c, ∀ y ∈ c, Reach f x y

theorem findCycle (S : Finset V) (hs : S.Nonempty) (f : V → V)
    (hf : ∀ v ∈ S, f v ∈ S) (hm : ∀ v ∈ S, f v ≠ v) :
    ∃ C : Cycle V, C.c ⊆ S ∧ C.f = f := by
  classical
  let A := S.powerset.filter fun t => t.Nonempty ∧ ∀ v ∈ t, f v ∈ t
  obtain ⟨c, hc, hmin⟩ := exists_min_image A card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), hs, hf⟩⟩
  obtain ⟨hsub, hn, hcl⟩ := mem_filter.mp hc
  have sub := mem_powerset.mp hsub
  refine ⟨⟨c, f, hn, hcl, fun v hv => hm v (sub hv), ?_⟩, sub, rfl⟩
  intro a ha b hb
  let t := c.filter (Reach f a)
  have htc : t ⊆ c := filter_subset ..
  have ht : t ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (htc.trans sub),
      ⟨a, mem_filter.mpr ⟨ha, .refl⟩⟩, ?_⟩
    intro v hv
    obtain ⟨hv, hr⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hcl v hv, hr.trans .step⟩
  have he := eq_of_subset_of_card_le htc (hmin t ht)
  exact (mem_filter.mp (show b ∈ t from he.symm ▸ hb)).2

theorem Cycle.size (C : Cycle V) : 2 ≤ C.c.card := by
  obtain ⟨v, hv⟩ := C.ne
  exact one_lt_card.mpr ⟨_, C.closed _ hv, v, hv, C.moves _ hv⟩

theorem Cycle.index (C : Cycle V) :
    ∃ e : Equiv.Perm C.c, (∀ i, (e i).val = C.f i) ∧ ∀ i j, Reach e i j := by
  let g : C.c → C.c := fun i => ⟨C.f i, C.closed i i.property⟩
  have ho (i j : C.c) : Reach g i j := by
    obtain ⟨k, hk⟩ := C.orbit i i.property j j.property
    refine ⟨k, Subtype.ext ?_⟩
    have h : ∀ n, (g^[n] i).val = C.f^[n] i.val := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg C.f ih
    exact (h k).trans hk
  have sur : Surjective g := by
    intro i
    obtain ⟨k, hk⟩ := ho (g i) i
    exact ⟨g^[k] i, by rw [← iterate_succ_apply' g k i, iterate_succ_apply, hk]⟩
  exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr sur, sur⟩, fun _ => rfl, ho⟩

theorem replace_one (hp : Tree r p) (hx : x ≠ r) (hy : ¬ Reach p (q x) x) :
    Tree r (mix {x} p q) := by
  let A := fun v => Reach (mix {x} p q) v r
  have step (v) (hne : v ≠ x) (hv : A (p v)) : A v := by
    apply Reach.step.trans
    simpa [mix, hne, A] using hv
  have hq : A (q x) := by
    apply (hp.path (q x)).back (A := fun v => ¬ Reach p v x → A v) (fun _ => .refl) _ hy
    intro v h h'
    exact step v (fun e => h' (e ▸ Reach.refl)) (h fun g => h' (Reach.step.trans g))
  have ax : A x := Reach.step.trans (by simpa [mix, A] using hq)
  refine ⟨by simp [mix, hx.symm, hp.fixed], fun v => (hp.path v).back (A := A) .refl ?_⟩
  intro w hw
  by_cases e : w = x
  · exact e.symm ▸ ax
  exact step w e hw

theorem csf_pref_acyclic (ht : RowsTree P) (hc : CSF P) (x : V) :
    Acyclic (Prefers P x) := by
  classical
  intro S hs
  by_contra! hn
  have aux (v : V) : ∃ w, v ∈ S → w ∈ S ∧ Prefers P x w v := by
    by_cases h : v ∈ S
    · obtain ⟨w, hw, hr⟩ := hn v h
      exact ⟨w, fun _ => ⟨hw, hr⟩⟩
    exact ⟨v, fun h' => (h h').elim⟩
  choose f hf using aux
  obtain ⟨C, hsub, hcf⟩ := findCycle S hs f (fun v h => (hf v h).1)
    (fun v h => (hf v h).2.1)
  obtain ⟨e, he, hor⟩ := C.index
  have w (i : C.c) : ∃ r, x ≠ r ∧ P r x = (e i).val ∧ ¬ Reach (P r) i.val x := by
    rw [he, hcf]
    exact (hf _ (hsub i.property)).2.2.2
  choose a ha hp hn using w
  have inj : Injective a := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    rw [← hp, ← hp, h]
  have h := hc _ a inj e hor {x} (fun i => by simp [(ha i).symm])
    (fun i => replace_one (ht _) (ha _) (by rw [hp]; exact hn _))
  obtain ⟨v, hv⟩ := C.ne
  let i : C.c := ⟨v, hv⟩
  have eq := h i x (mem_singleton_self _)
  rw [hp, hp, he (e i)] at eq
  exact C.moves _ (e i).property eq.symm

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
