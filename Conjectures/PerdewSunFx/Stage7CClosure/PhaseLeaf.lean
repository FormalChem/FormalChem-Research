import Stage7CClosure.PhaseBudgetProof
import Stage7CClosure.PhaseBudget058
import Stage7CClosure.PhaseBudget075
import Stage7CClosure.PhaseBudget125
import Stage7CClosure.PhaseFaces

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

theorem Mass.cells_sound {a b lo : ℕ} {cs : List Cell} {z : S6Box}
    (h : Mass.cells (Mass.budget b) a b lo cs = true)
    (hz : z ∈ boxes (scale a) (scale b) lo cs) (ha : 0 < (z.ta:ℝ))
    (ht : (z.ta:ℝ) < z.tb) (hu : (z.uc:ℝ) < z.ud) : remainder z ≤ z.rem := by
  induction cs generalizing lo with
  | nil => simp [boxes] at hz
  | cons c cs ih =>
    rw [Mass.cells,Bool.and_eq_true] at h
    rw [boxes,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact Mass.charge_le (top := c.negTop) ha ht hu h.1
    · exact ih h.2 hz

theorem Mass.strip_sound {s : Strip} {z : S6Box} (hb : band s ∈ spec.bands)
    (hz : z ∈ (band s).boxes) (hc : Mass.strip s = true) : remainder z ≤ z.rem := by
  obtain ⟨ha,ht,_,_,hu⟩ := corners hb hz
  exact Mass.cells_sound (a := s.left) (b := s.right) (cs := s.cells) (lo := 0) hc hz ha ht hu

theorem panel_leaf {s : Strip} {z : S6Box} (hb : band s ∈ spec.bands)
    (hz : z ∈ (band s).boxes) (hc : Mass.strip s = true)
    {w : Sample} (hd : lineOK z.uc z.ud w.sd w.yd = true)
    (hs : lineOK (z.ta*z.uc) (z.tb*z.ud) w.ss w.ys = true)
    (hn : ∀ i j, w.nodeOK z i j)
    (hw : ∀ i j, (w.net i j : ℝ) ≤ s6Eval z.poly 0 0) : LeafBound z :=
  leaf_of_sample hb hz (w := w) ⟨hd,hs,hn,hw,Mass.strip_sound hb hz hc⟩

namespace Envelope

abbrev first125 := sample125.box 1544252856 1628138936

theorem leaf125_of_nodes (hn : ∀ i j, sample125.sample.nodeOK first125 i j) :
    LeafBound first125 := by
  have hb : band Signed.signed125.1.1.1 ∈ spec.bands := at_index 125 (by decide +kernel)
  obtain ⟨hd,hs⟩ := Bool.and_eq_true_iff.mp prices125
  refine panel_leaf hb member125 Mass.strip125 ?_ ?_ hn ?_
  · change lineOK (radius 0) _ sample125.sd sample125.yd = true
    rw [show radius 0 = 0 by simp [radius]]
    exact price0_sound hd
  · change lineOK (_ * radius 0) _ sample125.ss sample125.ys = true
    rw [show radius 0 = 0 by simp [radius],mul_zero]
    exact price0_sound hs
  · intro i j
    simpa [Data.sample,Data.panel,first125,Data.box,box,s6Eval,s6TermEval,neg_div]
      using onNet_le controls125 i j

end Envelope
end Stage7C.Phase
