import Coeffs212_120

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check6_212_120 : Accept 6 .c120 grid212_120 :=
  ⟨⟨56,56,159⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

end RefinedBMV.Phase7H
