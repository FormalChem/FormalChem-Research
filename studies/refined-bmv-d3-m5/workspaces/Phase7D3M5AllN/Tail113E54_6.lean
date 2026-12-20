import Tail113Bands

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
open Tile
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

def spec54_6 : Plan := (.one .reverse (.patch .sum (.leaf ⟨(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf))))))))))))))))))),(.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))))))))))))))))))⟩)))

theorem proof54_6 : verifyAt fmt recd.moves 54 (scan ys 54 lines) 6 (rescale .c102 .r113 54 6) spec54_6 = true := by
  decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R113
