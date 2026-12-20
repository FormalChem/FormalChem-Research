import Coeffs122_102

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check6_122_102 : Accept 6 .c102 grid122_102 :=
  ⟨⟨61,91,191⟩,
    (.patch .sum (.fork (.fork (.leaf ⟨.direct,.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct⟩)) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
