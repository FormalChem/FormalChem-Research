import Coeffs113_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem check21_113_0 : Accept 21 .first grid113_0 :=
  ⟨⟨131,236,410⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
