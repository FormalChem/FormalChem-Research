import Coeffs131_201

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check12_131_201 : Accept 12 .c201 grid131_201 :=
  ⟨⟨61,61,159⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
