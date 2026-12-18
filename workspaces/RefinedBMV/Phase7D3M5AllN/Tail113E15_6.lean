import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec15_6 : Plan := (.one .swap (.binary ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),.direct,.direct,.direct,.direct,.direct⟩))

theorem proof15_6 : verifyAt fmt recd.moves 15 (scan ys 15 lines) 6 (rescale .c102 .r113 15 6) spec15_6 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
