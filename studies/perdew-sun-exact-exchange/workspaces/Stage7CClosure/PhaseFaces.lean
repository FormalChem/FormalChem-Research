import Stage7CClosure.PhaseSamples

noncomputable section
namespace Stage7C.Phase
open PerdewSunSchurPSD6
set_option maxHeartbeats 1400000
set_option maxRecDepth 32768

theorem price0_sound {b m c : ℚ} (h : price0 b m c = true) :
    lineOK 0 b m c = true := by
  obtain ⟨⟨h1,h2⟩,hs⟩ := by simpa only [price0,Bool.and_eq_true] using h
  rw [lineOK,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  exact ⟨⟨Or.inr h1,Or.inl h2⟩,hs⟩

/-- For a panel that touches the origin, certificates for the two lines,
the net, and the origin face reduce the remaining nodal work to 17 × 16. -/
def openNodes (d : Data) (a b : ℕ) :=
  each (fun i => prefixCheck (frame (argT a b i)) d.panel i 16) 17

theorem finish {d : Data} {a b : ℕ} {s : S6Band}
    (hs : s ∈ spec.bands) (hz : d.box a b ∈ s.boxes) (h0 : d.lo = 0)
    (hp : priceCheck b d = true) (hc : onNet d.panel = true)
    (hu : ∀ i, d.sample.nodeOK (d.box a b) i 16)
    (hm : remainderCheck (d.box a b) = true) (hn : openNodes d a b = true) :
    LeafBound (d.box a b) := by
  obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨ha,hb,_,_,hv⟩ := corners hs hz
  refine leaf_of_sample hs hz (w := d.sample) ⟨?_,?_,?_,?_,remainder_le hm ha hb hv⟩
  · change lineOK (radius d.lo) (radius d.cell.hi) d.sd d.yd = true
    rw [h0,show radius 0 = 0 by simp [radius]]
    exact price0_sound hd
  · change lineOK (scale a*radius d.lo) (scale b*radius d.cell.hi) d.ss d.ys = true
    rw [h0,show radius 0 = 0 by simp [radius],mul_zero]
    exact price0_sound ht
  · intro i j
    refine Fin.lastCases (hu i) (fun l => ?_) j
    exact nodes (a := a) (b := b) (p := d.panel) (s := d.sample)
      ⟨ofRat_has _,ofRat_has _,ofRat_has _,ofRat_has _⟩ rfl hv i l.castSucc l.isLt (each_lt hn i.isLt)
  · intro i j
    simpa [Data.sample,Data.panel,Data.box,box,s6Eval,s6TermEval,neg_div] using onNet_le hc i j

theorem at_index (i : ℕ) (hi : i < strips.length) : band strips[i] ∈ spec.bands :=
  List.mem_map_of_mem (List.getElem_mem hi)

theorem face100 (hm : remainderCheck (sample100.box 277573048 311127480) = true)
    (hn : openNodes sample100 277573048 311127480 = true) :
    LeafBound (sample100.box 277573048 311127480) :=
  finish (at_index 100 (by decide +kernel)) member100 rfl prices100 controls100 samples100 hm hn

theorem face125 (hm : remainderCheck (sample125.box 1544252856 1628138936) = true)
    (hn : openNodes sample125 1544252856 1628138936 = true) :
    LeafBound (sample125.box 1544252856 1628138936) :=
  finish (at_index 125 (by decide +kernel)) member125 rfl prices125 controls125 samples125 hm hn

theorem face132 (hm : remainderCheck (sample132.box 2114678200 2147483648) = true)
    (hn : openNodes sample132 2114678200 2147483648 = true) :
    LeafBound (sample132.box 2114678200 2147483648) :=
  finish (at_index 132 (by decide +kernel)) member132 rfl prices132 controls132 samples132 hm hn

def FromFace (z : S6Box) : Prop :=
  remainderCheck z = true ∧
    ((z = sample100.box 277573048 311127480 ∧ openNodes sample100 277573048 311127480 = true) ∨
     (z = sample125.box 1544252856 1628138936 ∧ openNodes sample125 1544252856 1628138936 = true) ∨
     (z = sample132.box 2114678200 2147483648 ∧ openNodes sample132 2114678200 2147483648 = true))

theorem fromFace_sound {z : S6Box} (h : FromFace z) : LeafBound z := by
  rcases h with ⟨hm,⟨rfl,hn⟩|⟨rfl,hn⟩|⟨rfl,hn⟩⟩
  · exact face100 hm hn
  · exact face125 hm hn
  · exact face132 hm hn

end Stage7C.Phase
