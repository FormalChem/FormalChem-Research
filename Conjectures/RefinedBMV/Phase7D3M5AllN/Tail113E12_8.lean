import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec12_8 : Plan := (.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))

theorem proof12_8 : verifyAt fmt recd.moves 12 (scan ys 12 lines) 8 (rescale .c102 .r113 12 8) spec12_8 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
