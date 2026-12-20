import Coeffs131_1

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check7_131_1 : Accept 7 .second grid131_1 :=
  ⟨⟨61,96,200⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

theorem check8_131_1 : Accept 8 .second grid131_1 :=
  ⟨⟨66,106,215⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
