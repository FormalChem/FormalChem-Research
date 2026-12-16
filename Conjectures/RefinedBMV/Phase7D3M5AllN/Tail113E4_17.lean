import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec4_17 : Plan := (.one .original (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩))

theorem proof4_17 : verifyAt fmt recd.moves 4 (scan ys 4 lines) 17 (rescale .c102 .r113 4 17) spec4_17 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
