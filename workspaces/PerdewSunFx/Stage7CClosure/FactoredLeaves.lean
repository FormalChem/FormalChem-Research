import Stage7CClosure.SeparableBernstein

noncomputable section
namespace Stage7C.Factored
open PerdewSunSchurPSD6 Dyad
set_option maxHeartbeats 650000
set_option exponentiation.threshold 1024

theorem cell_sound {g l r lo : ℕ} {ps : List Piece} {z : Cell} {w : Table}
    (hw : w.ok = true) (hs : safe w (l*2^97) (r*2^97) = true)
    (hg : amplitudesOK (l*2^321) (r*2^321) g = true)
    (hz : (run w g (l*2^97) (r*2^97) lo z.hi (z.negTop-z.err) ps).all id = true)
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
  rw [Signed.scale_val'] at ht ht'
  refine (run_sound hw hs hG hz ht ht' hu hu').trans ?_
  have hn : (z.negTop : ℝ) ≤ ((z.negTop - z.err : ℕ) : ℝ) + z.err := by
    exact_mod_cast (show z.negTop ≤ z.negTop - z.err + z.err by omega)
  norm_num [box,s6Eval,s6TermEval]
  linarith only [hn]

theorem selection {w : Plan} {g l r lo code : ℕ} {cs : List Cell}
    (hw : w.table.ok = true) (hs : safe w.table (l*2^97) (r*2^97) = true)
    (hg : amplitudesOK (l*2^321) (r*2^321) g = true)
    (hc : (cells w g (l*2^97) (r*2^97) lo code cs).all id = true) (hl : 0 < (scale l : ℝ)) :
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
      · exact cell_sound (l := l) (r := r) hw hs hg hc.1 hl
      · exact ih hc.2 z hm

def picked (p : Row) := selected true (p.1.1.1,p.2.code)

theorem row_sound {p : Row} (hp : p.1.1 ∈ checkedRows) (hr : refinedRow p.1 = true)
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
  rw [verified,Bool.and_eq_true,Bool.and_eq_true] at hc
  exact selection (w := plan) (l := w.1.left) (r := w.1.right) (lo := 0)
    (code := plan.code) (cs := w.1.cells) hc.1.1 hc.1.2 hg.1 hc.2 h z hz

end Stage7C.Factored
