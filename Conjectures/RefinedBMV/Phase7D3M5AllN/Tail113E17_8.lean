import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec17_8 : Plan := (.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof17_8 : verifyAt fmt recd.moves 17 (scan ys 17 lines) 8 (rescale .c102 .r113 17 8) spec17_8 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
