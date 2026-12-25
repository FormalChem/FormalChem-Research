module

public import FormalChemResearch.FancherHorowitz.SI1

@[expose] public section
noncomputable section
namespace FormalChemResearch.FancherHorowitz
open Finset Relation Function Chemlib.Foundations.MatrixTree
open Exchange (Reach)
open scoped Classical

variable {V E : Type} (G : Graph V E)

def Along (Z : Finset E) (a b : V) :=
  ReflTransGen (fun i j => ∃ e ∈ Z, G.tail e = i ∧ G.head e = j) a b

theorem leave {Z : Finset E} {a b : V} {C : Set V} (ha : a ∈ C) (hb : b ∉ C)
    (h : Along G Z a b) : ∃ e ∈ Z, G.tail e ∈ C ∧ G.head e ∉ C := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail y z _ hy ih =>
    by_cases hi : y ∈ C
    · obtain ⟨e,he,rfl,rfl⟩ := hy
      exact ⟨e,he,hi,hb⟩
    exact ih hi

private theorem no_return {r x : V} {T : Finset E} {C : Set V} {p : V → V}
    (ht : Tree G r T) (hd : Describes G r T p)
    (tight : cost (exitCost G C) T = floorCost C r)
    (hx : x ∈ C) {e : E} (he : e ∈ T) (hp : Reach p x (G.tail e))
    (hb : G.head e ∈ C) : G.tail e ∈ C := by
  have tree := (rooted_iff G hd).mp ht
  have cross {a b : V} (ha : a ∈ C) (h : Reach p a b) (hn : b ∉ C) :
      ∃ f ∈ T, G.tail f ∈ C ∧ G.head f ∉ C ∧
        Reach p a (G.tail f) ∧ Reach p (G.head f) b := by
    obtain ⟨n, hn'⟩ := h
    induction n generalizing a with
    | zero => exact (hn (hn' ▸ ha)).elim
    | succ n ih =>
      rw [iterate_succ_apply] at hn'
      by_cases h0 : p a ∈ C
      · obtain ⟨f,hf,hz,hout,hp',hq⟩ := ih h0 hn'
        exact ⟨f,hf,hz,hout,Reach.step.trans hp',hq⟩
      have hne : a ≠ r := by rintro rfl; exact h0 (hd.fixed.symm ▸ ha)
      obtain ⟨f,⟨hf,rfl⟩,_⟩ := hd.out a hne
      rw [(hd.edge f hf).2] at h0 hn'
      exact ⟨f,hf,ha,h0,.refl,n,hn'⟩
  by_contra hn
  obtain ⟨f,hf,ha,hoa,_,hpa⟩ := cross hx hp hn
  have nn (i : E) : 0 ≤ exitCost G C i := by unfold exitCost; split <;> norm_num
  have fa : exitCost G C f = 1 := ite_eq_left ⟨ha,hoa⟩
  unfold cost at tight
  by_cases hr : r ∈ C
  · have h := single_le_sum (f := exitCost G C) (fun i _ => nn i) hf
    rw [tight, fa, floorCost, ite_eq_left hr] at h
    exact one_ne_zero (le_antisymm h zero_le_one)
  obtain ⟨g,hg,hb',hob,hpb,_⟩ := cross hb (tree.path _) hr
  have hfg : f ≠ g := by
    rintro rfl
    have pe : Reach p (G.tail e) (G.head e) := ⟨1,(hd.edge e he).2⟩
    have pf : Reach p (G.tail f) (G.head f) := ⟨1,(hd.edge f hf).2⟩
    exact (hd.edge e he).1 (tree.only ((hd.edge e he).2.trans
      (tree.anti pe (hpb.trans (pf.trans hpa))).symm))
  have hsum := single_le_sum (f := exitCost G C) (s := T.erase f)
    (fun i _ => nn i) (mem_erase.mpr ⟨hfg.symm,hg⟩)
  rw [← add_sum_erase _ _ hf, floorCost, ite_eq_right hr, fa] at tight
  rw [show exitCost G C g = 1 from ite_eq_left ⟨hb',hob⟩] at hsum
  linarith

variable [Fintype E]

/-- Add a return edge until the prescribed edges connect in both directions.
Each return edge is excluded from the path starting at x by an exit penalty. -/
theorem path_prices (hs : Strong G) (Z : Finset E) (x : V)
    (hx : ∀ i, Along G Z x i) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e) ∧ (∀ e ∈ Z, Along G Z (G.head e) x → w e = 0) ∧
      ∀ r T p, Optimal G w r T → Describes G r T p →
        ∀ e ∈ T, Reach p x (G.tail e) → e ∈ Z := by
  let C := {i | Along G Z i x}
  have hxc : x ∈ C := ReflTransGen.refl
  by_cases hall : ∀ i, i ∈ C
  · let w (e : E) : ℝ := if e ∈ Z then 0 else 1
    have nn (e : E) : 0 ≤ w e := by unfold w; split <;> norm_num
    refine ⟨w, nn, fun e he _ => ite_eq_left he, fun r T p ht _ e he _ => ?_⟩
    have drain : Drains G r Z := by
      rintro B ⟨a,ha⟩ hr
      exact leave G ha hr (ReflTransGen.trans (hall a) (hx r))
    obtain ⟨U,hu,ht'⟩ := prune G drain
    have hz : cost w U = 0 := sum_eq_zero fun i hi => ite_eq_left (hu hi)
    have le := (single_le_sum (f := w) (fun i _ => nn i) he).trans ((ht.2 U ht').trans hz.le)
    by_contra hn
    norm_num [w,hn] at le
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  obtain ⟨e,_,he,he'⟩ := drains_univ G hs x Cᶜ ⟨i,hi⟩ (fun h => h hxc)
  have ha : G.tail e ∉ C := he
  have hb : G.head e ∈ C := not_not.mp he'
  have hn : e ∉ Z := fun he => ha (ReflTransGen.head ⟨e,he,rfl,rfl⟩ hb)
  let J := insert e Z
  have lift {i j : V} (h : Along G Z i j) : Along G J i j := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨f,hf,h⟩ := h
      exact ih.tail ⟨f,mem_insert_of_mem hf,h⟩
  obtain ⟨w,hw,hz,ho⟩ := path_prices hs J x (fun a => lift (hx a))
  let R := Z.filter (fun i => G.head i ∈ C)
  have inside : Inside G C R := by
    intro B sub ne hne
    obtain ⟨a,ha⟩ := ne
    have hy : ∃ b ∈ C, b ∉ B := by
      by_contra! hh
      exact hne (Set.Subset.antisymm sub hh)
    obtain ⟨b,hb,hb'⟩ := hy
    have path : Along G Z a b := ReflTransGen.trans (sub ha) (hx b)
    have hr : Along G R a b := by
      clear hb'
      induction path with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨f,hf,rfl,rfl⟩ := h
        exact (ih (ReflTransGen.head ⟨f,hf,rfl,rfl⟩ hb)).tail
          ⟨f,mem_filter.mpr ⟨hf,hb⟩,rfl,rfl⟩
    obtain ⟨f,hf,h1,h2⟩ := leave G ha hb' hr
    exact ⟨f,hf,h1,(mem_filter.mp hf).2,h2⟩
  have free (f : E) (hf : f ∈ R) : w f = 0 :=
    hz f (mem_insert_of_mem (mem_filter.mp hf).1) (lift (mem_filter.mp hf).2)
  refine ⟨w + exitCost G C, fun f => add_nonneg (hw f) ?_, ?_, ?_⟩
  · unfold exitCost; split <;> norm_num
  · intro f hf hp
    have h : G.head f ∈ C := hp
    simp [hz f (mem_insert_of_mem hf) (lift hp), exitCost, h]
  intro r T p ht hd f hf hp
  obtain ⟨hopt,htight⟩ := penalty G hs ⟨x,hxc⟩ inside hw free ht
  rcases mem_insert.mp (ho r T p hopt hd f hf hp) with rfl | h
  · exact (ha (no_return G ht.1 hd htight hxc hf hp hb)).elim
  exact h
termination_by Fintype.card E - Z.card
decreasing_by
  have hlt : Z.card < J.card := by simp [J,hn]
  have := card_le_univ J
  change Fintype.card E - J.card < Fintype.card E - Z.card
  omega

end FormalChemResearch.FancherHorowitz
