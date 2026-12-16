import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec14_7 : Plan := (.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))

theorem proof14_7 : verifyAt fmt recd.moves 14 (scan ys 14 lines) 7 (rescale .c102 .r113 14 7) spec14_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
