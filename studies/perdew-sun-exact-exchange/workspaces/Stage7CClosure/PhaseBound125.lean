import Stage7CClosure.PhaseLeaf
import Stage7CClosure.PhaseFrozenProof
import Stage7CClosure.PhaseRadial12500
import Stage7CClosure.PhaseRadial12501
import Stage7CClosure.PhaseRadial12502
import Stage7CClosure.PhaseRadial12503
import Stage7CClosure.PhaseRadial12504
import Stage7CClosure.PhaseRadial12505
import Stage7CClosure.PhaseRadial12506
import Stage7CClosure.PhaseRadial12507
import Stage7CClosure.PhaseRadial12508
import Stage7CClosure.PhaseRadial12509
import Stage7CClosure.PhaseRadial12510
import Stage7CClosure.PhaseRadial12511
import Stage7CClosure.PhaseRadial12512
import Stage7CClosure.PhaseRadial12513
import Stage7CClosure.PhaseRadial12514
import Stage7CClosure.PhaseRadial12515
import Stage7CClosure.PhaseRadial12516

noncomputable section
namespace Stage7C.Phase.Vector.Band125
open PerdewSunSchurPSD6
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

private theorem row (i : Fin 17) {w : Frame} {p : Matrices}
    (hm : agrees (argT 1544252856 1628138936 i.val) p = true)
    (hf : sameFrame w (restore (argT 1544252856 1628138936 i.val) p) = true)
    (ha : admissible w.t = true) (hn : each (pointCheck w sample125.panel i.val) 16 = true) :
    ∀ j, sample125.sample.nodeOK Envelope.first125 i j := by
  have hb : band Signed.signed125.1.1.1 ∈ spec.bands := at_index 125 (by decide +kernel)
  have hh : prefixCheck w sample125.panel i.val 16 = true := Bool.and_eq_true_iff.mpr ⟨ha,hn⟩
  rw [frozen_check hf] at hh
  intro j
  refine Fin.lastCases (samples125 i) (fun k => ?_) j
  exact restored_nodes (a := 1544252856) (b := 1628138936) (p := sample125.panel)
    (s := sample125.sample) ⟨ofRat_has _,ofRat_has _,ofRat_has _,ofRat_has _⟩ rfl
    (corners hb member125).2.2.2.2 i k.castSucc k.isLt hm hh

theorem nodes : ∀ i j, sample125.sample.nodeOK Envelope.first125 i j := by
  intro i
  fin_cases i
  · exact row 0 Row00.matrices_ok Row00.frozen_ok Row00.admissible_ok Row00.radial_ok
  · exact row 1 Row01.matrices_ok Row01.frozen_ok Row01.admissible_ok Row01.radial_ok
  · exact row 2 Row02.matrices_ok Row02.frozen_ok Row02.admissible_ok Row02.radial_ok
  · exact row 3 Row03.matrices_ok Row03.frozen_ok Row03.admissible_ok Row03.radial_ok
  · exact row 4 Row04.matrices_ok Row04.frozen_ok Row04.admissible_ok Row04.radial_ok
  · exact row 5 Row05.matrices_ok Row05.frozen_ok Row05.admissible_ok Row05.radial_ok
  · exact row 6 Row06.matrices_ok Row06.frozen_ok Row06.admissible_ok Row06.radial_ok
  · exact row 7 Row07.matrices_ok Row07.frozen_ok Row07.admissible_ok Row07.radial_ok
  · exact row 8 Row08.matrices_ok Row08.frozen_ok Row08.admissible_ok Row08.radial_ok
  · exact row 9 Row09.matrices_ok Row09.frozen_ok Row09.admissible_ok Row09.radial_ok
  · exact row 10 Row10.matrices_ok Row10.frozen_ok Row10.admissible_ok Row10.radial_ok
  · exact row 11 Row11.matrices_ok Row11.frozen_ok Row11.admissible_ok Row11.radial_ok
  · exact row 12 Row12.matrices_ok Row12.frozen_ok Row12.admissible_ok Row12.radial_ok
  · exact row 13 Row13.matrices_ok Row13.frozen_ok Row13.admissible_ok Row13.radial_ok
  · exact row 14 Row14.matrices_ok Row14.frozen_ok Row14.admissible_ok Row14.radial_ok
  · exact row 15 Row15.matrices_ok Row15.frozen_ok Row15.admissible_ok Row15.radial_ok
  · exact row 16 Row16.matrices_ok Row16.frozen_ok Row16.admissible_ok Row16.radial_ok

theorem first : LeafBound Envelope.first125 := Envelope.leaf125_of_nodes nodes

end Stage7C.Phase.Vector.Band125
