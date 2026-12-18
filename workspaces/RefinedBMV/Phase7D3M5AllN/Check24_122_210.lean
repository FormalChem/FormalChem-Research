import Coeffs122_210

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem check24_122_210 : Accept 24 .c210 grid122_210 :=
  ⟨⟨121,121,279⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
