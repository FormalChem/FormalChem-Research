import Tail221_1Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def p20 : List (Nat × List Int) := bands221_1 20

theorem row20 : Segment fmt.base xs table[20]!.2 p20 :=
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.of_check (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R221_1
