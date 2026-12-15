import Coeffs311_102

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check7_311_102 : Accept 7 .c102 grid311_102 :=
  ⟨⟨66,101,208⟩,
    (.patch .sum (.fork (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩))),
    by decide +kernel⟩

theorem check8_311_102 : Accept 8 .c102 grid311_102 :=
  ⟨⟨71,111,223⟩,
    (.patch .sum (.fork (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
