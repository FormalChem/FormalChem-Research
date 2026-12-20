import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedLeaves
import Stage7CClosure.SignedRect

noncomputable section
namespace Stage7C.Signed
open PerdewSunSchurPSD6 Dyad
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000

theorem time_sound {ss : List Span} {g a b c d h q : ℕ} {xs : List (ℕ × Bool)} {t u : ℝ}
    (hs : ss.all Span.check = true) (hz : (time ss g a b c d h q xs).all id = true)
    (hg : StripAt g t) (ht : val a < t) (ht' : t ≤ val b)
    (hu : pos c < u) (hu' : u ≤ pos d) (hh : (h:ℝ)/2^120 ≤ profile u) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  induction xs generalizing a with
  | nil =>
    simp [time] at hz
    exact False.elim (ht.not_ge (hz.symm ▸ ht'))
  | cons x xs ih =>
    obtain ⟨i,f⟩ := x
    rw [time] at hz
    split at hz
    · simp at hz
    · rename_i s he
      have hm : s ∈ ss := List.mem_of_getElem? he
      simp only [List.all_cons,Bool.and_eq_true,id_eq,beq_iff_eq] at hz
      rcases le_or_gt t (val s.b) with hr | hr
      · exact rect_sound (List.all_eq_true.mp hs _ hm) hz.1.2 hg
          (by rw [hz.1.1]; exact ht) hr hu hu' hh
      · exact ih hz.2 hr

theorem grid_sound {ss : List Span} {g a b lo hi q : ℕ} {ps : Pieces} {t u : ℝ}
    (hs : ss.all Span.check = true) (hz : (grid ss g a b lo hi q ps).all id = true)
    (hg : StripAt g t) (ht : val a < t) (ht' : t ≤ val b)
    (hu : pos lo < u) (hu' : u ≤ pos hi) :
    u * complexResidual certificate spec.alpha profile t u ≤ -(q:ℝ)/2^100 := by
  induction ps generalizing lo with
  | nil =>
    simp [grid] at hz
    exact False.elim (hu.not_ge (hz.symm ▸ hu'))
  | cons p ps ih =>
    obtain ⟨v,w,ts⟩ := p
    simp only [grid,List.all_cons,List.all_append,Bool.and_eq_true,id_eq] at hz
    rcases le_or_gt u (pos v) with h | h
    · exact time_sound hs hz.2.1 hg ht ht' hu h (local_price_sound hz.1 hu h)
    · exact ih hz.2.2 h

theorem scale_val' (l : ℕ) : (scale l : ℝ) = val (↑(l*2^97 : ℕ) : ℤ) := by
  norm_num [scale,val,unit]; ring

theorem cell_sound {g l r lo : ℕ} {ps : Pieces} {z : Cell} {ss : List Span}
    (hs : ss.all Span.check = true)
    (hg : amplitudesOK (l*2^321) (r*2^321) g = true)
    (hz : (grid ss g (l*2^97) (r*2^97) lo z.hi (z.negTop-z.err) ps).all id = true)
    (hl : 0 < (scale l : ℝ)) :
    LeafBound (box (scale l) (scale r) lo z) := by
  intro t u ht ht' hu hu'
  change (scale l : ℝ) < t at ht
  change t ≤ (scale r : ℝ) at ht'
  change (radius lo : ℝ) < u at hu
  change u ≤ (radius z.hi : ℝ) at hu'
  rw [Dyad.radial_eq,← pos_eq] at hu hu'
  have hG : StripAt g t := by
    rw [scale_val] at ht ht' hl
    exact ⟨⟨_,_,hg,hl,ht,ht'⟩⟩
  rw [scale_val'] at ht ht'
  refine (grid_sound hs hz hG ht ht' hu hu').trans ?_
  have hn : (z.negTop : ℝ) ≤ ((z.negTop - z.err : ℕ) : ℝ) + z.err := by
    exact_mod_cast (show z.negTop ≤ z.negTop - z.err + z.err by omega)
  norm_num [box,s6Eval,s6TermEval]
  linarith only [hn]

theorem selection {w : Plan} {g l r lo code : ℕ} {cs : List Cell}
    (hs : w.spans.all Span.check = true) (hg : amplitudesOK (l*2^321) (r*2^321) g = true)
    (hc : (cells w g l r lo code cs).all id = true) (hl : 0 < (scale l : ℝ)) :
    ∀ z ∈ select true l r lo code cs, LeafBound z := by
  induction cs generalizing lo code with
  | nil => simp [select]
  | cons c cs ih =>
    intro z hz
    rw [select] at hz
    by_cases h : limb code 144 0 = 0
    · simp only [cells,h,beq_self_eq_true,↓reduceIte] at hc
      simp [h] at hz
      exact ih hc z hz
    · simp only [cells,beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,↓reduceIte,
        List.all_append,Bool.and_eq_true] at hc
      simp [h] at hz
      rcases hz with rfl | hm
      · exact cell_sound (l := l) (r := r) (ss := w.spans) hs hg hc.1 hl
      · exact ih hc.2 z hm

def picked (p : RowPlan) := selected true (p.1.1.1,p.2.code)
def pending (p : RowPlan) := selected false (p.1.1.1,p.2.code)

theorem row_sound {p : RowPlan} (hp : p.1.1 ∈ checkedRows) (hr : refinedRow p.1 = true)
    (hc : verified p = true) : ∀ z ∈ picked p, LeafBound z := by
  obtain ⟨⟨w,f⟩,plan⟩ := p
  intro z hz
  have hm := (row_partition (w.1,plan.code) z).mpr (.inl hz)
  have h := (Stage7C.corners (row_band (w := w) hp) hm).1
  have hv := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) _ (row_band (w := w) hp)
  rw [(bandCheck_boxes hv _ hm).2.1] at h
  have hg := check_cons
    (x := amplitudesOK (w.1.left*2^321) (w.1.right*2^321) f.gramBounds)
    (xs := cellChecks f (w.1.left*2^321) (w.1.right*2^321) 0 f.code w.1.cells) hr
  rw [verified,Bool.and_eq_true] at hc
  exact selection (w := plan) (l := w.1.left) (r := w.1.right) (lo := 0)
    (code := plan.code) (cs := w.1.cells) hc.1 hg.1 hc.2 h z hz

end Stage7C.Signed
