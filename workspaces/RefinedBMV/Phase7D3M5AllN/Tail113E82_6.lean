import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec82_6 : Plan := (.one .original (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))))

theorem proof82_6 : verifyAt fmt recd.moves 82 (scan ys 82 lines) 6 (rescale .c102 .r113 82 6) spec82_6 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
