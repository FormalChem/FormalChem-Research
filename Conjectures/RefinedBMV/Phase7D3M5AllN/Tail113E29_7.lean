import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec29_7 : Plan := (.one .original (.patch .sum (.fork (.fork (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩)) (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct⟩))))

theorem proof29_7 : verifyAt fmt recd.moves 29 (scan ys 29 lines) 7 (rescale .c102 .r113 29 7) spec29_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
