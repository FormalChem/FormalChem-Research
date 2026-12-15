import BoxPSplit
import BoxNormalize

namespace RefinedBMV.AllNCubic.Interior

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def boxInputPM : List BoxAtom := [
  ⟨-3, 0, 2, 0, 0, 0, 0, 12⟩,
  ⟨-3, 0, 2, 0, 1, 0, 0, 6⟩,
  ⟨-3, 0, 2, 0, 1, 0, 1, 6⟩,
  ⟨-3, 0, 1, 0, 1, 0, 1, 6⟩,
  ⟨-3, 0, 1, 0, 2, 0, 1, 6⟩,
  ⟨-3, 0, 1, 0, 2, 0, 2, 6⟩,
  ⟨-2, 0, 0, 0, 3, 0, 0, -1⟩,
  ⟨-2, 0, 0, 0, 3, 0, 1, -3⟩,
  ⟨-2, 0, 0, 0, 3, 0, 2, -2⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, -12⟩,
  ⟨0, 0, 0, 0, 1, 0, 0, 6⟩
]

theorem box_input_pm : boxExprTerms boxPM = boxInputPM.map BoxAtom.toTerm := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
