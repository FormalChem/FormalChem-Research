import Coeffs131_102
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five25_131_102 : AcceptFive 5 .c102 grid131_102 :=
  ⟨⟨36,61,194⟩,
    (.patch .sum (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf)⟩)) (.leaf ⟨.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf)⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
