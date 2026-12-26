module
/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: Edmonds module decomposition.
-/

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Cycle

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
open Finset
variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Cycle V}
  {r s x y z w e : V} {p q : V → V}

structure Break (C : Cycle V) (p : V → V) (e : V) : Prop where
  mem : e ∈ C.c
  miss : p e ≠ C.f e
  rest : ∀ x ∈ C.c, x ≠ e → p x = C.f x

def EdmondsModule (P : V → V → V) (C : Cycle V) := ∀ r, ∃ e, Break C (P r) e

theorem Tree.missing (ht : Tree r p) (C : Cycle V) : ∃ e ∈ C.c, p e ≠ C.f e := by
  by_contra! h
  obtain ⟨x, hx⟩ := C.ne
  have hr := (ht.path x).forward (A := fun v => v ∈ C.c) hx
    (fun v hv => by rw [h _ hv]; exact C.closed _ hv)
  exact C.moves _ hr ((h _ hr).symm.trans ht.fixed)

/- From a missing tail v, propagate "reaches v in the tree" once around the
cycle. Two missing tails would then be mutually reachable. -/
theorem Cycle.module_of_maximal (ht : RowsTree P)
    (h : ∀ x ∈ C.c, ∀ r, P r x ≠ C.f x → Reach (P r) (C.f x) x) :
    EdmondsModule P C := by
  intro r
  have all (v) (hv : v ∈ C.c) (hm : P r v ≠ C.f v) (u) (hu : u ∈ C.c) :
      Reach (P r) u v := by
    apply (C.orbit v hv u hu).forward (A := fun b => b ∈ C.c ∧ Reach (P r) b v)
      ⟨hv, .refl⟩ _ |>.2
    rintro b ⟨hb, hr⟩
    refine ⟨C.closed _ hb, ?_⟩
    by_cases he : P r b = C.f b
    · rw [← he]
      exact hr.tail (by rintro rfl; exact hm he)
    exact (h _ hb _ he).trans hr
  obtain ⟨v, hv, hm⟩ := (ht r).missing C
  refine ⟨v, hv, hm, fun u hu hne => ?_⟩
  by_contra hm'
  exact hne ((ht r).anti (all v hv hm u hu) (all u hu hm' v hv))

theorem pref_acyclic_exists_edmondsModule [Fintype V] (ht : RowsTree P)
    (h : ∀ x, Acyclic (Prefers P x)) (hn : 2 ≤ Fintype.card V) :
    ∃ C : Cycle V, EdmondsModule P C := by
  classical
  have hu : 1 < (univ : Finset V).card := by rw [card_univ]; exact hn
  obtain ⟨a, _, b, _, hab⟩ := one_lt_card.mp hu
  have aux (x : V) : ∃ y, Arc P x y ∧ ∀ z, Arc P x z → ¬ Prefers P x z y := by
    obtain ⟨r, hr⟩ : ∃ r, x ≠ r := by
      by_cases e : x = a
      · exact ⟨b, e.symm ▸ hab⟩
      exact ⟨a, e⟩
    obtain ⟨y, hy, hm⟩ := h x (univ.filter (Arc P x))
      ⟨P r x, mem_filter.mpr ⟨mem_univ _, r, hr, rfl⟩⟩
    exact ⟨y, (mem_filter.mp hy).2, fun z hz => hm z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  choose f hf hg using aux
  have hne (x) : f x ≠ x := by
    obtain ⟨r, hr, he⟩ := hf x
    exact fun eq => hr ((ht r).only (he.trans eq))
  obtain ⟨C, _, he⟩ := findCycle univ ⟨a, mem_univ _⟩ f (fun _ _ => mem_univ _)
    (fun x _ => hne x)
  refine ⟨C, Cycle.module_of_maximal ht ?_⟩
  rw [he]
  intro x _ r hm
  by_cases e : x = r
  · subst x; exact (ht r).path _
  by_contra hn'
  exact hg x _ ⟨r, e, rfl⟩ ⟨hm, hf x, r, e, rfl, hn'⟩

theorem Break.back (b : Break C p e) {A : V → Prop} (he : A e)
    (hs : ∀ v ∈ C.c, A (p v) → A v) (hx : x ∈ C.c) : A x := by
  apply (C.orbit x hx e b.mem).back (A := fun v => v ∈ C.c → A v) (fun _ => he) _ hx
  intro v h hv
  by_cases he' : v = e
  · exact he'.symm ▸ he
  apply hs _ hv
  rw [b.rest _ hv he']
  exact h (C.closed _ hv)

theorem Break.path (b : Break C p e) (hx : x ∈ C.c) : Reach p x e :=
  b.back (A := fun v => Reach p v e) .refl (fun _ _ h => Reach.step.trans h) hx

theorem Break.root (b : Break C p e) (ht : Tree r p) (hr : r ∈ C.c) : r = e := by
  by_contra h
  exact C.moves _ hr ((b.rest _ hr h).symm.trans ht.fixed)

theorem Break.exit (b : Break C p e) (ht : Tree r p) (hne : e ≠ r) : p e ∉ C.c :=
  fun h => hne (ht.only (ht.anti (b.path h) .step))

theorem Break.leaves (b : Break C p e) (hx : x ∈ C.c) (hy : p x ∉ C.c) :
    x = e := by
  by_contra h
  exact hy (by rw [b.rest _ hx h]; exact C.closed _ hx)

theorem Break.noReturn (b : Break C p e) (ht : Tree r p)
    (hx : x ∈ C.c) (hy : y ∉ C.c) (hxy : Reach p x y) (hz : z ∈ C.c) :
    ¬ Reach p y z := by
  have h : y ∈ C.c ∨ Reach p e y := by
    apply hxy.forward (A := fun v => v ∈ C.c ∨ Reach p e v) (.inl hx)
    intro v hv
    rcases hv with hv | hv
    · by_cases he : v = e
      · subst v; exact .inr .step
      exact .inl (by rw [b.rest _ hv he]; exact C.closed _ hv)
    exact .inr (hv.trans .step)
  intro h'
  exact hy ((ht.anti (h.resolve_left hy) (h'.trans (b.path hz))) ▸ b.mem)

theorem edmondsModule_chordless_and_no_reentry (ht : RowsTree P) (hm : EdmondsModule P C) :
    (∀ x ∈ C.c, ∀ y ∈ C.c, Arc P x y → y = C.f x) ∧
    ∀ r x, x ∈ C.c → ∀ y, y ∉ C.c → Reach (P r) x y →
      ∀ z ∈ C.c, ¬ Reach (P r) y z := by
  constructor
  · rintro x hx _ hy ⟨r, hr, rfl⟩
    obtain ⟨e, b⟩ := hm r
    apply b.rest _ hx
    rintro rfl
    exact b.exit (ht r) hr hy
  intro r x hx y hy h z hz
  obtain ⟨e, b⟩ := hm r
  exact b.noReturn (ht r) hx hy h hz

theorem Tree.change (hp : Tree r p) (hq : q r = r)
    (h : ∀ v, q v ≠ p v → Reach q v r) : Tree r q := by
  refine ⟨hq, fun v => (hp.path v).back (A := fun w => Reach q w r) .refl ?_⟩
  intro w hw
  by_cases he : q w = p w
  · exact Reach.step.trans (he.symm ▸ hw)
  exact h _ he

theorem mix_inside [Fintype V] (ht : RowsTree P) (hm : EdmondsModule P C)
    (hr : r ∈ C.c) (hs : s ∈ C.c) :
    Tree r (mix C.cᶜ (P r) (P s)) := by
  obtain ⟨e, b⟩ := hm r
  let q := mix C.cᶜ (P r) (P s)
  have h (x) (hx : x ∈ C.c) : Reach q x r := by
    apply b.back (A := fun v => Reach q v r) (by rw [← b.root (ht r) hr]; exact .refl) _ hx
    intro v hv hp
    exact Reach.step.trans (by simpa [q, mix, hv] using hp)
  refine ⟨by simp [mix, hr, (ht r).fixed], fun x =>
    ((ht s).path x).back (A := fun v => Reach q v r) (h s hs) ?_⟩
  intro v hv
  by_cases he : v ∈ C.c
  · exact h _ he
  exact Reach.step.trans (by simpa [q, mix, he] using hv)

theorem edmondsModule_roots_agree_outside [Fintype V] (ht : RowsTree P) (hp : PairFree P)
    (hm : EdmondsModule P C) (hr : r ∈ C.c) (hs : s ∈ C.c) (hx : x ∉ C.c) :
    P r x = P s x :=
  hp r s C.cᶜ (by simp [hr]) (by simp [hs]) (mix_inside ht hm hr hs)
    (mix_inside ht hm hs hr) x (mem_compl.mpr hx)


theorem edmondsModule_unique_in (ht : RowsTree P) (hp : PairFree P)
    (hm : EdmondsModule P C) (hw : w ∉ C.c) (hx : x ∈ C.c) (hy : y ∈ C.c)
    (ha : Arc P w x) (hb : Arc P w y) : x = y := by
  obtain ⟨r, hr, rfl⟩ := ha
  obtain ⟨s, hs, rfl⟩ := hb
  obtain ⟨_, b⟩ := hm r
  obtain ⟨_, d⟩ := hm s
  exact hp r s {w} (by simp [hr.symm]) (by simp [hs.symm])
    (replace_one (ht r) hr fun h => b.noReturn (ht r) hy hw h hx .step)
    (replace_one (ht s) hs fun h => d.noReturn (ht s) hx hw h hy .step)
    w (mem_singleton_self _)

theorem mix_exit (ht : RowsTree P) (hm : EdmondsModule P C) (hw : w ∉ C.c)
    (hx : x ∈ C.c) (hy : y ∈ C.c) (ha : P r x = w) (hb : P s y = w) :
    r ∉ C.c ∧ Tree r (mix C.c (P r) (P s)) := by
  obtain ⟨e, b⟩ := hm r
  obtain ⟨d, g⟩ := hm s
  have ex := b.leaves hx (ha.symm ▸ hw)
  have ey := g.leaves hy (hb.symm ▸ hw)
  subst e d
  have hr : r ∉ C.c := by
    intro h
    have eq := b.root (ht r) h
    subst x
    exact hw (ha ▸ (ht r).fixed.symm ▸ h)
  let q := mix C.c (P r) (P s)
  have reach : Reach q w r := by
    apply ((ht r).path w).back (A := fun v => Reach (P r) w v → Reach q v r)
      (fun _ => .refl) _ .refl
    intro v hv hv'
    have hn : v ∉ C.c := fun hv'' =>
      b.noReturn (ht r) hx hw (ha ▸ Reach.step) hv'' hv'
    exact Reach.step.trans (by simpa [q, mix, hn] using hv (hv'.trans .step))
  refine ⟨hr, (ht r).change (by simp [mix, hr, (ht r).fixed]) ?_⟩
  intro v h
  have hv : v ∈ C.c := by by_contra hn; exact h (by simp [mix, hn])
  apply g.back (A := fun a => Reach q a r) _ _ hv
  · exact Reach.step.trans (by simpa [q, mix, hy, hb] using reach)
  intro a ha' h'
  exact Reach.step.trans (by simpa [q, mix, ha'] using h')

theorem edmondsModule_unique_out (ht : RowsTree P) (hp : PairFree P)
    (hm : EdmondsModule P C) (hw : w ∉ C.c) (hx : x ∈ C.c) (hy : y ∈ C.c)
    (ha : Arc P x w) (hb : Arc P y w) : x = y := by
  obtain ⟨r, _, ha⟩ := ha
  obtain ⟨s, _, hb⟩ := hb
  obtain ⟨hr, h⟩ := mix_exit ht hm hw hx hy ha hb
  obtain ⟨hs, g⟩ := mix_exit ht hm hw hy hx hb ha
  obtain ⟨_, b⟩ := hm s
  have eq := (hp r s _ hr hs h g x hx).symm.trans ha
  exact (b.leaves hx (eq.symm ▸ hw)).trans (b.leaves hy (hb.symm ▸ hw)).symm

end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
