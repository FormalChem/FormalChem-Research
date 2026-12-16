import Tail221_120Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def p13 : List (Nat × List Int) := bands221_120 13

theorem row13 : Segment fmt.base xs table[13]!.2 p13 :=
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.of_check (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
