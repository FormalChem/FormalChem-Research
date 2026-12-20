import Stage7CClosure.RefinedInterval

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option exponentiation.threshold 1024

theorem refined_cell_sound {l r lo code : ℕ} {w : Refinement} {z : Cell}
    (hG : amplitudesOK (l*2^321) (r*2^321) w.gramBounds = true)
    (hc : refinedCell w (l*2^321) (r*2^321) lo code z = true)
    (hl : 0 < (scale l : ℝ)) :
    LeafBound (box (scale l) (scale r) lo z) := by
  intro t u ht ht' hu hu'
  change (scale l : ℝ) < t at ht
  change t ≤ (scale r : ℝ) at ht'
  change (radius lo : ℝ) < u at hu
  change u ≤ (radius z.hi : ℝ) at hu'
  rw [scale_val] at ht ht' hl
  rw [radial_eq] at hu hu'
  have hg : StripAt w.gramBounds t := ⟨⟨l*2^321,r*2^321,hG,hl,ht,ht'⟩⟩
  have he : u * complexResidual certificate spec.alpha profile t u ≤
      -val ((z.negTop - z.err)*2^252) := by
    simp only [refinedCell] at hc
    split at hc
    · rw [Bool.and_eq_true] at hc
      exact refined_sound hc.2 hg hl ht ht' hu hu' (price_val hc.1 hu hu')
    · exact grid_sound hc hg ht ht' hu hu'
  refine he.trans ?_
  have hn : (z.negTop : ℝ) ≤ ((z.negTop - z.err : ℕ) : ℝ) + z.err := by
    exact_mod_cast (show z.negTop ≤ z.negTop - z.err + z.err by omega)
  norm_num [box, s6Eval, s6TermEval, val, D]
  linarith only [hn]

theorem refined_selection {l r lo code : ℕ} {w : Refinement} {cs : List Cell}
    (hG : amplitudesOK (l*2^321) (r*2^321) w.gramBounds = true)
    (hc : (cellChecks w (l*2^321) (r*2^321) lo code cs).all id = true)
    (hl : 0 < (scale l : ℝ)) :
    ∀ z ∈ select true l r lo code cs, LeafBound z := by
  induction cs generalizing lo code with
  | nil => simp [select]
  | cons c cs ih =>
    intro z hz
    rw [select] at hz
    by_cases h : limb code 144 0 = 0
    · simp only [cellChecks, h, beq_self_eq_true, ↓reduceIte] at hc
      simp [h] at hz
      exact ih hc z hz
    · simp only [cellChecks, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
        List.all_cons, Bool.and_eq_true, id_eq] at hc
      simp [h] at hz
      rcases hz with rfl | hm
      · exact refined_cell_sound (l := l) (r := r) (w := w) hG hc.1 hl
      · exact ih hc.2 z hm

def newlySelected (p : RefinedRow) := selected true (p.1.1,p.2.code)
def outstanding (p : RefinedRow) := selected false (p.1.1,p.2.code)

theorem check_cons {x : Bool} {xs : List Bool} (h : (x::xs).all id = true) :
    x = true ∧ xs.all id = true := by
  rw [List.all_cons,Bool.and_eq_true] at h
  exact h

theorem row_sound {p : RefinedRow} (hp : p.1 ∈ checkedRows) (hc : refinedRow p = true) :
    ∀ z ∈ newlySelected p, LeafBound z := by
  obtain ⟨w,f⟩ := p
  intro z hz
  have hm : z ∈ (band w.1).boxes := (row_partition (w.1,f.code) z).mpr (.inl hz)
  have h := (corners (row_band (w := w) hp) hm).1
  have hv := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) _ (row_band (w := w) hp)
  rw [(bandCheck_boxes hv _ hm).2.1] at h
  have hh := check_cons
    (x := amplitudesOK (w.1.left*2^321) (w.1.right*2^321) f.gramBounds)
    (xs := cellChecks f (w.1.left*2^321) (w.1.right*2^321) 0 f.code w.1.cells) hc
  exact refined_selection (l := w.1.left) (r := w.1.right) (w := f)
    (lo := 0) (code := f.code) (cs := w.1.cells) hh.1 hh.2 h z hz

end Stage7C.Dyad
