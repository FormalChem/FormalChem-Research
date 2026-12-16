import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec5_15 : Plan := (.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))

theorem proof5_15 : verifyAt fmt recd.moves 5 (scan ys 5 lines) 15 (rescale .c102 .r113 5 15) spec5_15 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
