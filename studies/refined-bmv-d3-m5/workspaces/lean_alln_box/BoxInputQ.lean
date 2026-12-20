import BoxNormalize
import BoxExpressions

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def boxInputQ : List BoxAtom := [
  ⟨0, 0, 0, 0, 0, 4, 0, 1⟩
]

theorem box_input_q : boxExprTerms boxQExpr = boxInputQ.map BoxAtom.toTerm := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
