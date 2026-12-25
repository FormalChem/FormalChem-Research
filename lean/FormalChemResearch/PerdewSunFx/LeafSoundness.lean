module

public import FormalChemResearch.PerdewSunFx.MinorantCheck

public section
namespace FormalChemResearch.PerdewSunFx.Minorant

open Reciprocal

theorem spline_lower_endpoint (p : Span) (hp : p.l < p.r) (l : ℕ) (ps : List Panel)
    (h : scan p l ps = true) (x : ℝ)
    (hl : l < x * 10^9) (hz : p.l ≤ x * 10^9) (hr : x * 10^9 ≤ p.r)
    (hs : p.l < x * 10^9 ∨ ∀ s ∈ ps, p.l ≠ s.right) :
    evaluate p (x*10^9) / 10^36 ≤ spline l ps x := by
  induction ps generalizing l with
  | nil => contradiction
  | cons s ss ih =>
    simp only [scan, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨ha,hc⟩,ht⟩
    rw [spline]
    by_cases hle : x * 10^9 ≤ s.right
    · have he : ¬s.right ≤ p.l := by
        intro hle'
        have h' : x * 10^9 ≤ p.l := hle.trans (by exact_mod_cast hle')
        rcases hs with h|h
        · exact h.not_ge h'
        · exact h s List.mem_cons_self (le_antisymm (by exact_mod_cast hz.trans hle) hle')
      apply le_add_of_le_of_nonneg _ (spline_nonneg _ _ _)
      rw [← panel_value l s ha x hl hle]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply check_sound p (asSpan l s) hp ha (hc.resolve_left he)
      · simp only [asSpan, Nat.cast_max]
        exact max_le hz hl.le
      · simp only [asSpan, Nat.cast_min]
        exact le_min hr hle
    · have hn : ¬p.r ≤ s.right := fun e => hle (hr.trans (by exact_mod_cast e))
      exact le_add_of_nonneg_of_le (piece_nonneg _ _ _) (ih _ (ht.resolve_left hn) (lt_of_not_ge hle)
        (hs.imp_right fun hh t ht => hh t (List.mem_cons_of_mem s ht)))

theorem spline_lower (p : Span) (hp : p.l < p.r) (l : ℕ) (ps : List Panel)
    (h : scan p l ps = true) (x : ℝ)
    (hl : l < x * 10^9) (hz : p.l < x * 10^9) (hr : x * 10^9 ≤ p.r) :
    evaluate p (x*10^9) / 10^36 ≤ spline l ps x :=
  spline_lower_endpoint p hp l ps h x hl hz.le hr (.inl hz)

theorem chart_lower (w : ℕ) (h : accepted w = true) (x : ℝ)
    (hz : (unpack w).l < x * 10^9) (hr : x * 10^9 ≤ (unpack w).r) :
    evaluate (unpack w) (x*10^9) / 10^36 ≤ chart D128.tailCap D128.lastKnot D128.panels x := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx : (0:ℝ) < x * 10^9 := lt_of_le_of_lt (by positivity) hz
  refine le_add_of_le_of_nonneg (spline_lower _ h.1 _ _ h.2 x (by simpa using hx) hz hr) ?_
  apply Set.indicator_nonneg _ _
  intro t ht
  have hh : 0 ≤ t := (show 0 ≤ node D128.lastKnot by unfold node; positivity).trans ht.le
  unfold D128.tailCap
  positivity

end FormalChemResearch.PerdewSunFx.Minorant
