import Tail311_102Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def p2 : List (Nat × List Int) := bands311_102 2

theorem row2 : Segment fmt.base xs table[2]!.2 p2 :=
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.of_check (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
