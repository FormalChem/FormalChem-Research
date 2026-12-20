import Coeffs131_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem check24_131_0 : Accept 24 .first grid131_0 :=
  ⟨⟨146,266,455⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
