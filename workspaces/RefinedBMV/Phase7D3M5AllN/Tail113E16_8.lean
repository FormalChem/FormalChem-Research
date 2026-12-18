import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec16_8 : Plan := (.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof16_8 : verifyAt fmt recd.moves 16 (scan ys 16 lines) 8 (rescale .c102 .r113 16 8) spec16_8 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
