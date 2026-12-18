import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec22_7 : Plan := (.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof22_7 : verifyAt fmt recd.moves 22 (scan ys 22 lines) 7 (rescale .c102 .r113 22 7) spec22_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
