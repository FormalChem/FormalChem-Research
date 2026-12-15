import BoxPSplit
import BoxNormalize

namespace RefinedBMV.AllNCubic.Interior

set_option maxHeartbeats 0
set_option maxRecDepth 40000

def boxInputPA : List BoxAtom := [
  ⟨27, 3, 3, 1, 0, 2, 0, -8⟩,
  ⟨27, 3, 3, 1, 0, 2, 1, -8⟩,
  ⟨27, 3, 2, 1, 0, 1, 0, -8⟩,
  ⟨27, 3, 2, 1, 1, 1, 0, -16⟩,
  ⟨27, 3, 2, 1, 1, 1, 1, -16⟩,
  ⟨27, 3, 1, 1, 1, 0, 0, -8⟩,
  ⟨27, 3, 1, 1, 2, 0, 0, -8⟩,
  ⟨27, 3, 1, 1, 2, 0, 1, -8⟩,
  ⟨28, 4, 3, 0, 0, 3, 0, -4⟩,
  ⟨28, 4, 3, 0, 0, 3, 1, -12⟩,
  ⟨28, 4, 3, 0, 0, 3, 2, -8⟩,
  ⟨28, 4, 2, 0, 1, 2, 0, -12⟩,
  ⟨28, 4, 2, 0, 1, 2, 1, -36⟩,
  ⟨28, 4, 2, 0, 1, 2, 2, -24⟩,
  ⟨28, 4, 1, 0, 2, 1, 0, -12⟩,
  ⟨28, 4, 1, 0, 2, 1, 1, -36⟩,
  ⟨28, 4, 1, 0, 2, 1, 2, -24⟩,
  ⟨28, 4, 0, 0, 3, 0, 0, -4⟩,
  ⟨28, 4, 0, 0, 3, 0, 1, -12⟩,
  ⟨28, 4, 0, 0, 3, 0, 2, -8⟩,
  ⟨30, 6, 1, 0, 0, 1, 0, 8⟩,
  ⟨30, 6, 0, 0, 1, 0, 0, 8⟩
]

theorem box_input_pa : boxExprTerms boxPA = boxInputPA.map BoxAtom.toTerm := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
