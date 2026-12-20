import Coeffs311_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check18_311_0 : Accept 18 .first grid311_0 :=
  ⟨⟨116,206,365⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
