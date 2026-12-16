import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec18_7 : Plan := (.one .original (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct⟩))))

theorem proof18_7 : verifyAt fmt recd.moves 18 (scan ys 18 lines) 7 (rescale .c102 .r113 18 7) spec18_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
