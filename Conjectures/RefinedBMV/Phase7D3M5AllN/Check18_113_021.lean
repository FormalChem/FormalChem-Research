import Coeffs113_021

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check18_113_021 : Accept 18 .c021 grid113_021 :=
  ⟨⟨91,91,219⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
