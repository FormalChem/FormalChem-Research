import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec4_18 : Plan := (.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))

theorem proof4_18 : verifyAt fmt recd.moves 4 (scan ys 4 lines) 18 (rescale .c102 .r113 4 18) spec4_18 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
