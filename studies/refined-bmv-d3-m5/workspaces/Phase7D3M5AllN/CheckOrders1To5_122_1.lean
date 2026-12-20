import Coeffs122_1

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_122_1 : Accept 1 .second grid122_1 :=
  ⟨⟨31,36,110⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check2_122_1 : Accept 2 .second grid122_1 :=
  ⟨⟨36,46,125⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check3_122_1 : Accept 3 .second grid122_1 :=
  ⟨⟨41,56,140⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check4_122_1 : Accept 4 .second grid122_1 :=
  ⟨⟨46,66,155⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check5_122_1 : Accept 5 .second grid122_1 :=
  ⟨⟨51,76,170⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
