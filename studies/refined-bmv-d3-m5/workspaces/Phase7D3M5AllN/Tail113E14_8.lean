import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec14_8 : Plan := (.one .original (.binary ⟨.direct,(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof14_8 : verifyAt fmt recd.moves 14 (scan ys 14 lines) 8 (rescale .c102 .r113 14 8) spec14_8 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
