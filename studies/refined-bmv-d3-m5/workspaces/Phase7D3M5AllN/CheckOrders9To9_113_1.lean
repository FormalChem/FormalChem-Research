import Coeffs113_1

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check9_113_1 : Accept 9 .second grid113_1 :=
  ⟨⟨71,116,230⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
