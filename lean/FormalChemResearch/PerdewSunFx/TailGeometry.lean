module

public import FormalChemResearch.PerdewSunFx.BoxCodes

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Partition
@[expose] def narrow (inv : Bool) : Tree → Cell → Bool
  | .terminal k, b => k != 1 || (!inv && 200000*b.v ≤ 2^40)
  | .split v l r, b => bisectible b v && narrow inv l (b.child v false) &&
      narrow inv r (b.child v true)

@[expose] def inspectRoot (i j : ℕ) (inv : Bool) :=
  match radial[i]?, angle[j]?, parse (codeAt i j inv) with
  | some p, some q, some t => narrow inv t ⟨p.1,p.2,q.1,q.2⟩
  | _,_,_ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem widths_checked :
    ((List.range 24).all fun i => (List.range 25).all fun j =>
      inspectRoot i j false && inspectRoot i j true) = true := by decide +kernel

private theorem narrow_sound {t : Tree} {b c : Box} {k : ℕ} {inv : Bool}
    (h : Reached t b k c) (hk : k = 1) {s : Cell} (hs : s.asBox = b)
    (ok : narrow inv t s = true) : inv = false ∧ c.y₁ ≤ 1/200000 := by
  induction h generalizing s with
  | stop k b =>
    subst k
    simp [narrow] at ok
    refine ⟨ok.1,?_⟩
    rw [← hs,Cell.asBox,root]
    have hp : 200000*(s.v:ℝ) ≤ 2^40 := by exact_mod_cast ok.2
    dsimp only
    linarith
  | left _ ih =>
    simp only [narrow,Bool.and_eq_true] at ok
    exact ih hk ((cell_half _ _ _ ok.1.1).trans (by rw [hs])) ok.1.2
  | right _ ih =>
    simp only [narrow,Bool.and_eq_true] at ok
    exact ih hk ((cell_half _ _ _ ok.1.1).trans (by rw [hs])) ok.2

theorem tail_width {inv : Bool} {c : Box} (h : Leaf inv 1 c) :
    inv = false ∧ c.y₁ ≤ 1/200000 := by
  obtain ⟨i,j,p,q,t,hp,hq,ht,hc⟩ := h
  have hi := (List.getElem?_eq_some_iff.mp hp).choose.trans_le chart_grid.1.le
  have hj := (List.getElem?_eq_some_iff.mp hq).choose.trans_le chart_grid.2.1.le
  have h := List.all_eq_true.mp (List.all_eq_true.mp widths_checked i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at h
  have he : inspectRoot i j inv = true := by cases inv; exact h.1; exact h.2
  rw [inspectRoot,hp,hq,ht] at he
  exact narrow_sound hc rfl (s:=⟨p.1,p.2,q.1,q.2⟩) rfl he

end FormalChemResearch.PerdewSunFx.D128
