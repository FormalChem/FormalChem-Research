import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec6_13 : Plan := (.one .original (.binary ⟨.direct,(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof6_13 : verifyAt fmt recd.moves 6 (scan ys 6 lines) 13 (rescale .c102 .r113 6 13) spec6_13 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
