import Stage7CClosure.PhasePanel
import Stage7CClosure.PhaseLeaf
import Stage7CClosure.PhaseFrozenProof

noncomputable section
namespace Stage7C.Phase.Vector
open PerdewSunSchurPSD6
set_option maxHeartbeats 1000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 1024

theorem positive_line {a b m c : ℚ} (h : price a b m c = true) : lineOK a b m c = true := by
  simp only [price,Bool.and_eq_true] at h
  rw [lineOK,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  exact ⟨⟨Or.inl h.1.1,Or.inl h.1.2⟩,h.2⟩

theorem checked_row {a b : ℕ} {d : Data} (i : Fin 17) {w : Frame} {p : Matrices}
    (hu : (radius d.lo:ℝ) < radius d.cell.hi)
    (hm : agrees (argT a b i.val) p = true)
    (hf : sameFrame w (restore (argT a b i.val) p) = true)
    (ha : admissible w.t = true) (hn : each (pointCheck w d.panel i.val) 17 = true) :
    ∀ j, d.sample.nodeOK (d.box a b) i j := by
  have h : prefixCheck w d.panel i.val 17 = true := Bool.and_eq_true_iff.mpr ⟨ha,hn⟩
  rw [frozen_check hf] at h
  intro j
  exact restored_nodes (a := a) (b := b) (p := d.panel) (s := d.sample)
    ⟨ofRat_has _,ofRat_has _,ofRat_has _,ofRat_has _⟩ rfl hu i j j.isLt hm h

theorem leaf_of_panel {d : Data} {s : Strip} {a b : ℕ} (hb : band s ∈ spec.bands)
    (hp : Mass.strip s = true) (hz : d.box a b ∈ (band s).boxes)
    (hl : lines a b d = true) (hc : onNet d.panel = true)
    (hs : (radius d.lo:ℝ) < radius d.cell.hi → ∀ i j, d.sample.nodeOK (d.box a b) i j) :
    LeafBound (d.box a b) := by
  have hu : (radius d.lo:ℝ) < radius d.cell.hi := (corners hb hz).2.2.2.2
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hl
  refine panel_leaf hb hz hp (w := d.sample) (positive_line h1) (positive_line h2)
    (hs hu) ?_
  intro i j
  simpa [Data.sample,Data.panel,Data.box,box,s6Eval,s6TermEval,neg_div] using onNet_le hc i j

namespace Band125

abbrev target (d : Data) := d.box 1544252856 1628138936

theorem leaf {d : Data} (hz : target d ∈ (band Signed.signed125.1.1.1).boxes)
    (hl : lines 1544252856 1628138936 d = true)
    (hc : onNet d.panel = true)
    (hs : (radius d.lo:ℝ) < radius d.cell.hi → ∀ i j, d.sample.nodeOK (target d) i j) :
    LeafBound (target d) :=
  leaf_of_panel (at_index 125 (by decide +kernel)) Mass.strip125 hz hl hc hs

end Band125
end Stage7C.Phase.Vector
