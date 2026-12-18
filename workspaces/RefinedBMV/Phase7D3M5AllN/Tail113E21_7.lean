import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec21_7 : Plan := (.one .original (.binary ⟨(.split 1 1 (.fork .leaf .leaf)),(.split 1 1 (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩))

theorem proof21_7 : verifyAt fmt recd.moves 21 (scan ys 21 lines) 7 (rescale .c102 .r113 21 7) spec21_7 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
