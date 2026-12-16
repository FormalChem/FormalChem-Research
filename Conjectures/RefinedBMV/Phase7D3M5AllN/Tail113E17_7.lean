import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec17_7 : Plan := (.one .swap (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))

theorem proof17_7 : verifyAt fmt recd.moves 17 (scan ys 17 lines) 7 (rescale .c102 .r113 17 7) spec17_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
