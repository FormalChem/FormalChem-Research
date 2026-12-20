import Tail122_1Data

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def p19 : List (Nat × List Int) := bands122_1 19

theorem row19 : Segment fmt.base xs table[19]!.2 p19 :=
  Segment.join 10 (Segment.of_check (by decide +kernel)) <|
  Segment.of_check (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R122_1
