import Tail113Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

noncomputable def p15 : List (Nat × List Int) := bands113 15

theorem row15 : Segment fmt.base xs table[15]!.2 p15 :=
  (Segment.join 10 (Segment.of_check (by decide +kernel)) (Segment.join 10 (Segment.of_check (by decide +kernel)) (Segment.join 10 (Segment.of_check (by decide +kernel)) (Segment.join 10 (Segment.of_check (by decide +kernel)) (Segment.join 10 (Segment.of_check (by decide +kernel)) (Segment.of_check (by decide +kernel)))))))

end RefinedBMV.Phase7H.Newton.Sweep.R113
