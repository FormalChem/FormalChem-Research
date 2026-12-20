import Coeffs131_102

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_131_102 : Accept 1 .c102 grid131_102 :=
  ⟨⟨36,41,118⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check2_131_102 : Accept 2 .c102 grid131_102 :=
  ⟨⟨41,51,133⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check3_131_102 : Accept 3 .c102 grid131_102 :=
  ⟨⟨46,61,148⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct⟩))),
    by decide +kernel⟩

theorem check4_131_102 : Accept 4 .c102 grid131_102 :=
  ⟨⟨51,71,163⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩))),
    by decide +kernel⟩

theorem check5_131_102 : Accept 5 .c102 grid131_102 :=
  ⟨⟨56,81,178⟩,
    (.patch .sum (.fork (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩) (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf)⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
