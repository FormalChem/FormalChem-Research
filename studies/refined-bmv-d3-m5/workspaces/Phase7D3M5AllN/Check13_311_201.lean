import Coeffs311_201

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check13_311_201 : Accept 13 .c201 grid311_201 :=
  ⟨⟨66,66,169⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
