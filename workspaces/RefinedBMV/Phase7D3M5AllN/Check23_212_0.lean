import Coeffs212_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem check23_212_0 : Accept 23 .first grid212_0 :=
  ⟨⟨141,256,440⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
