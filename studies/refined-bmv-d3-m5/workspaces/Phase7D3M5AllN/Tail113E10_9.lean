import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec10_9 : Plan := (.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))

theorem proof10_9 : verifyAt fmt recd.moves 10 (scan ys 10 lines) 9 (rescale .c102 .r113 10 9) spec10_9 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
