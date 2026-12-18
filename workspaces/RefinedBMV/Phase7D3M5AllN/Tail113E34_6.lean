import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec34_6 : Plan := (.one .original (.patch .sum (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf)),(.split 1 1 (.fork (.fork .leaf .leaf) .leaf))⟩)) (.leaf ⟨(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf)),(.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf))⟩))))

theorem proof34_6 : verifyAt fmt recd.moves 34 (scan ys 34 lines) 6 (rescale .c102 .r113 34 6) spec34_6 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
