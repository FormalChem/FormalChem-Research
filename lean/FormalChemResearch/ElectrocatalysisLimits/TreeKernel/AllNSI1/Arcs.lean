/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

All-N SI-1: arc elimination.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1.Contract

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {P : V → V → V} {C : Cycle V}
  {x y z w r : V} {p : V → V}

omit [DecidableEq V] in
theorem Arc.ne (h : Arc P x y) (ht : RowsTree P) : x ≠ y := by
  obtain ⟨r,hr,rfl⟩ := h
  exact fun e => hr ((ht r).only e.symm)

theorem cycle_arc (ht : RowsTree P) (hm : EdmondsModule P C) (hx : x ∈ C.c) :
    Arc P x (C.f x) := by
  obtain ⟨e,b⟩ := hm (C.f x)
  have h := b.root (ht _) (C.closed _ hx)
  subst e
  exact ⟨_, (C.moves _ hx).symm, b.rest _ hx (C.moves _ hx).symm⟩

theorem proj_injective (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (ha : Arc P x y) (hb : Arc P z w) (hn : C.proj x ≠ C.proj y)
    (h : C.proj x = C.proj z) (g : C.proj y = C.proj w) : x = z ∧ y = w := by
  rcases C.same h with rfl|⟨hx,hz⟩
  · refine ⟨rfl, ?_⟩
    rcases C.same g with he|⟨hy,hw⟩
    · exact he
    exact edmondsModule_unique_in ht hp hm
      (fun hx => hn (by rw [C.proj_in hx, C.proj_in hy])) hy hw ha hb
  have hy : y ∉ C.c := fun hy => hn (by rw [C.proj_in hx, C.proj_in hy])
  have he := (C.same g).resolve_right (fun t => hy t.1)
  subst w
  exact ⟨edmondsModule_unique_out ht hp hm hy hx hz ha hb, rfl⟩

variable [Fintype V]

theorem proj_arc (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C)
    (ha : Arc P x y) (hn : C.proj x ≠ C.proj y) :
    Arc (C.shrink P) (C.proj x) (C.proj y) := by
  obtain ⟨r,_,rfl⟩ := ha
  obtain ⟨_,b⟩ := hm r
  have he := (b.pack_step x).resolve_left hn.symm
  rw [← shrink_proj ht hp hm] at he
  refine ⟨_, ?_, he⟩
  intro h
  rw [h, (shrink_rows ht hm _).fixed] at he
  exact hn (h.trans he)

omit [Fintype V] in
theorem preimage_arc (ht : RowsTree P) (hm : EdmondsModule P C)
    {i j : C.Q} (ha : Arc (C.shrink P) i j) :
    ∃ x y, Arc P x y ∧ C.proj x = i ∧ C.proj y = j := by
  have hn := ha.ne (shrink_rows ht hm)
  obtain ⟨r,_,rfl⟩ := ha
  suffices ∃ x, C.proj x = i ∧ C.proj (P (C.rep r) x) = C.shrink P r i by
    obtain ⟨x,hx,hy⟩ := this
    refine ⟨x,_,⟨C.rep r,?_,rfl⟩,hx,hy⟩
    intro h
    rw [h, (ht _).fixed] at hy
    exact hn (hx.symm.trans ((congrArg C.proj h).trans hy))
  cases i with
  | none =>
    obtain ⟨e,b⟩ := hm (C.rep r)
    exact ⟨e, C.proj_in b.mem, b.pack_in.symm⟩
  | some x => exact ⟨x.val, C.proj_out x.property, rfl⟩

open scoped Classical in
def support (P : V → V → V) : Finset (V × V) :=
  univ.filter fun a => Arc P a.1 a.2

omit [DecidableEq V] in
@[simp] theorem mem_support {a : V × V} : a ∈ support P ↔ Arc P a.1 a.2 := by
  classical
  simp [support]

/-- Projection restricts to a bijection on the non-cycle support arcs. -/
theorem support_arc_bijOn (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C) :
    Set.BijOn (fun a : V × V => (C.proj a.1, C.proj a.2))
      (↑((support P).filter fun a => C.proj a.1 ≠ C.proj a.2))
      (↑(support (C.shrink P))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_support.mpr (proj_arc ht hp hm (mem_support.mp ha) h)
  · intro a ha b hb h
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨h₁,h₂⟩ := proj_injective ht hp hm (mem_support.mp ha)
      (mem_support.mp (mem_filter.mp hb).1) hn (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact Prod.ext h₁ h₂
  · intro b hb
    have ha := mem_support.mp hb
    obtain ⟨x,y,h,hx,hy⟩ := preimage_arc ht hm ha
    exact ⟨(x,y), mem_filter.mpr ⟨mem_support.mpr h, fun e =>
      ha.ne (shrink_rows ht hm) (hx.symm.trans (e.trans hy))⟩, Prod.ext hx hy⟩

theorem support_card_contract (ht : RowsTree P) (hp : PairFree P) (hm : EdmondsModule P C) :
    (support P).card = (support (C.shrink P)).card + C.c.card := by
  let d (a : V × V) := C.proj a.1 ≠ C.proj a.2
  rw [← card_filter_add_card_filter_not (s := support P) d]
  congr 1
  · have h := support_arc_bijOn ht hp hm
    exact card_nbij _ h.1 h.2.1 h.2.2
  · symm
    apply card_bij (fun v _ => (v, C.f v))
    · intro v hv
      refine mem_filter.mpr ⟨mem_support.mpr (cycle_arc ht hm hv), ?_⟩
      simp [d, C.proj_in hv, C.proj_in (C.closed _ hv)]
    · intro v _ w _ h
      exact congrArg Prod.fst h
    rintro ⟨x,y⟩ ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h : Arc P x y := mem_support.mp ha
    obtain ⟨hx,hy⟩ := (C.same (not_not.mp he)).resolve_left (h.ne ht)
    exact ⟨x,hx, Prod.ext rfl ((edmondsModule_chordless_and_no_reentry ht hm).1
      _ hx _ hy h).symm⟩

end
end FormalChemResearch.ElectrocatalysisLimits.TreeKernel.AllNSI1
