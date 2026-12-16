import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec23_7 : Plan := (.one .original (.patch .sum (.fork (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩))))

theorem proof23_7 : verifyAt fmt recd.moves 23 (scan ys 23 lines) 7 (rescale .c102 .r113 23 7) spec23_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
