/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: contraction of modules.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Module

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
open Finset Function
noncomputable section
variable {V : Type*} [DecidableEq V] {P : V → V → V} {p q : V → V} {x y r s e : V}
namespace Cycle
variable (C : Cycle V)

abbrev Q := Option {x : V // x ∉ C.c}
def proj (x : V) : C.Q := if h : x ∈ C.c then none else some ⟨x,h⟩
def rep : C.Q → V
  | none => C.ne.choose
  | some x => x.val

@[simp] theorem proj_in (h : x ∈ C.c) : C.proj x = none := by simp [proj, h]
theorem proj_out (h : x ∉ C.c) : C.proj x = some ⟨x,h⟩ := by simp [proj, h]
@[simp] theorem proj_rep (i : C.Q) : C.proj (C.rep i) = i := by
  cases i with
  | none => exact C.proj_in C.ne.choose_spec
  | some x => exact C.proj_out x.property

theorem rep_proj (h : x ∉ C.c) : C.rep (C.proj x) = x := by rw [C.proj_out h]; rfl

theorem same (h : C.proj x = C.proj y) : x = y ∨ (x ∈ C.c ∧ y ∈ C.c) := by
  by_cases hx : x ∈ C.c <;> by_cases hy : y ∈ C.c
  · exact .inr ⟨hx,hy⟩
  · rw [C.proj_in hx, C.proj_out hy] at h; contradiction
  · rw [C.proj_out hx, C.proj_in hy] at h; contradiction
  exact .inl (by rw [← C.rep_proj hx, h, C.rep_proj hy])

def gap (p : V → V) : V := by
  classical
  exact if h : ∃ v, Break C p v then h.choose else C.ne.choose

def pack (p : V → V) : C.Q → C.Q
  | none => C.proj (p (C.gap p))
  | some x => C.proj (p x)

def shrink (P : V → V → V) (i : C.Q) := C.pack (P (C.rep i))

theorem pack_out (p : V → V) (hx : x ∉ C.c) :
    C.pack p (C.proj x) = C.proj (p x) := by rw [C.proj_out hx]; rfl

theorem card [Fintype V] : Fintype.card C.Q = Fintype.card V - C.c.card + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun v => v ∈ C.c), Fintype.card_coe]

end Cycle
variable {C : Cycle V}

theorem Break.gap (b : Break C p e) : C.gap p = e := by
  have h : ∃ v, Break C p v := ⟨_,b⟩
  rw [Cycle.gap, dite_eq_left h]
  by_contra he
  exact h.choose_spec.miss (b.rest _ h.choose_spec.mem he)

theorem Break.pack_in (b : Break C p e) : C.pack p none = C.proj (p e) := by
  rw [Cycle.pack, b.gap]

theorem Break.pack_step (b : Break C p e) (v : V) :
    C.proj (p v) = C.proj v ∨ C.pack p (C.proj v) = C.proj (p v) := by
  by_cases hv : v ∈ C.c
  · rw [C.proj_in hv]
    by_cases h : v = e
    · subst v; exact .inr b.pack_in
    exact .inl (by rw [b.rest _ hv h, C.proj_in (C.closed _ hv)])
  exact .inr (C.pack_out _ hv)

theorem Break.contract (b : Break C p e) (ht : Tree r p) :
    Tree (C.proj r) (C.pack p) := by
  constructor
  · by_cases hr : r ∈ C.c
    · rw [C.proj_in hr, b.pack_in, ← b.root ht hr, ht.fixed, C.proj_in hr]
    rw [C.pack_out _ hr, ht.fixed]
  intro i
  rw [← C.proj_rep i]
  apply (ht.path _).back (A := fun v => Reach (C.pack p) (C.proj v) (C.proj r)) .refl
  intro v hv
  rcases b.pack_step v with h|h
  · rwa [h] at hv
  exact Reach.step.trans (h.symm ▸ hv)

theorem Break.expand (b : Break C p e) (hr : p r = r)
    (ht : Tree (C.proj r) (C.pack p)) : Tree r p := by
  let A (i : C.Q) := ∀ v, C.proj v = i → Reach p v r
  have base : A (C.proj r) := by
    intro v hv
    rcases C.same hv with h|⟨h,h'⟩
    · subst v; exact .refl
    have he : r = e := by
      by_contra hn
      exact C.moves _ h' ((b.rest _ h' hn).symm.trans hr)
    rw [he]; exact b.path h
  refine ⟨hr, fun v => (ht.path (C.proj v)).back (A := A) base ?_ v rfl⟩
  rintro _ h x rfl
  by_cases hx : x ∈ C.c
  · rw [C.proj_in hx, b.pack_in] at h
    exact (b.path hx).trans (Reach.step.trans (h _ rfl))
  exact Reach.step.trans (h _ (C.pack_out _ hx).symm)

theorem shrink_rows (ht : RowsTree P) (hm : EdmondsModule P C) : RowsTree (C.shrink P) := by
  intro i
  obtain ⟨e,b⟩ := hm (C.rep i)
  have h := b.contract (ht _)
  rw [C.proj_rep] at h
  exact h

theorem shrink_proj [Fintype V] (ht : RowsTree P) (hp : PairFree P)
    (hm : EdmondsModule P C) (r : V) :
    C.shrink P (C.proj r) = C.pack (P r) := by
  unfold Cycle.shrink
  by_cases hr : r ∈ C.c
  · let s := C.rep (C.proj r)
    have hs : s ∈ C.c := by unfold s; rw [C.proj_in hr]; exact C.ne.choose_spec
    funext i
    cases i with
    | none =>
      obtain ⟨e,b⟩ := hm r
      obtain ⟨d,g⟩ := hm s
      change C.pack (P s) none = _
      rw [g.pack_in, b.pack_in, ← g.root (ht s) hs, ← b.root (ht r) hr,
        (ht s).fixed, (ht r).fixed, C.proj_in hr, C.proj_in hs]
    | some x =>
      exact congrArg C.proj (edmondsModule_roots_agree_outside ht hp hm hs hr x.property)
  rw [C.rep_proj hr]


variable [Fintype V]

def Cycle.pull (C : Cycle V) (S : Finset C.Q) := univ.filter fun v => C.proj v ∈ S

@[simp] theorem Cycle.mem_pull {S : Finset C.Q} : x ∈ C.pull S ↔ C.proj x ∈ S := by
  simp [Cycle.pull]

/-- Pulling a column set back along projection exchanges either the entire
cycle or none of it. Packing commutes with that exchange. -/
theorem pack_mix (hm : EdmondsModule P C) (r s : V) (S : Finset C.Q) :
    (∃ e, Break C (mix (C.pull S) (P r) (P s)) e) ∧
    C.pack (mix (C.pull S) (P r) (P s)) = mix S (C.pack (P r)) (C.pack (P s)) := by
  let p := mix (C.pull S) (P r) (P s)
  let t := if none ∈ S then s else r
  obtain ⟨e,b⟩ := hm t
  have he (v) (hv : v ∈ C.c) : p v = P t v := by
    by_cases hn : none ∈ S <;> simp [p, mix, C.proj_in hv, t, hn]
  have g : Break C p e :=
    ⟨b.mem, by rw [he _ b.mem]; exact b.miss,
      fun v hv hn => (he _ hv).trans (b.rest _ hv hn)⟩
  refine ⟨⟨_,g⟩, ?_⟩
  change C.pack p = _
  funext i
  cases i with
  | none =>
    rw [g.pack_in, he _ b.mem, ← b.pack_in]
    by_cases hn : none ∈ S <;> simp [mix, t, hn]
  | some v =>
    by_cases hv : some v ∈ S <;> simp [Cycle.pack, p, mix, C.proj_out v.property, hv]

theorem expand_mix (ht : RowsTree P) (hm : EdmondsModule P C)
    {i j : C.Q} {S : Finset C.Q} (hi : i ∉ S)
    (h : Tree i (mix S (C.shrink P i) (C.shrink P j))) :
    Tree (C.rep i) (mix (C.pull S) (P (C.rep i)) (P (C.rep j))) := by
  obtain ⟨⟨_,b⟩, he⟩ := pack_mix hm (C.rep i) (C.rep j) S
  apply b.expand (by simp [mix, hi, (ht _).fixed])
  rw [C.proj_rep, he]
  exact h

theorem pack_agree (hm : EdmondsModule P C) {S : Finset C.Q}
    (h : ∀ x ∈ C.pull S, P r x = P s x) (i) (hi : i ∈ S) :
    C.pack (P r) i = C.pack (P s) i := by
  have eq : mix (C.pull S) (P s) (P r) = P s := by
    funext v
    by_cases hv : v ∈ C.pull S
    · simp [mix, hv, h _ hv]
    simp [mix, hv]
  have he := (pack_mix hm s r S).2
  rw [eq] at he
  simpa [mix, hi] using (congrFun he i).symm

theorem shrink_csf (ht : RowsTree P) (hm : EdmondsModule P C) (hc : CSF P) :
    CSF (C.shrink P) := by
  intro I _ a ha e ho S hs h i
  have hg := hc I (C.rep ∘ a) ((show LeftInverse C.proj C.rep from C.proj_rep).injective.comp ha)
    e ho (C.pull S) (by intro j; simp [hs]) (fun j => expand_mix ht hm (hs _) (h j))
  exact pack_agree hm (hg i)

theorem shrink_pair (ht : RowsTree P) (hm : EdmondsModule P C) (hp : PairFree P) :
    PairFree (C.shrink P) := by
  intro i j S hi hj h g
  exact pack_agree hm (hp _ _ (C.pull S) (by simp [hi]) (by simp [hj])
    (expand_mix ht hm hi h) (expand_mix ht hm hj g))

end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
