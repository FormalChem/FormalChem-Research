import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec7_12 : Plan := (.one .original (.binary ⟨.direct,(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof7_12 : verifyAt fmt recd.moves 7 (scan ys 7 lines) 12 (rescale .c102 .r113 7 12) spec7_12 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
