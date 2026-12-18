import Coeffs131_1

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check11_131_1 : Accept 11 .second grid131_1 :=
  ⟨⟨81,136,260⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct,.direct⟩))),
    by decide +kernel⟩

end RefinedBMV.Phase7H
