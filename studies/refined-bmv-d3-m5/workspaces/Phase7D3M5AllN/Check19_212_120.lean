import Coeffs212_120

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check19_212_120 : Accept 19 .c120 grid212_120 :=
  ⟨⟨121,121,293⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

end RefinedBMV.Phase7H
