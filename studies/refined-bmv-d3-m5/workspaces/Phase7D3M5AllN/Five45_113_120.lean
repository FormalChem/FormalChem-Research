import Coeffs113_120
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five45_113_120 : AcceptFive 9 .c120 grid113_120 :=
  ⟨⟨51,51,170⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

end RefinedBMV.Phase7H
