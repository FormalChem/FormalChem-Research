import Coeffs311_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check6_311_0 : Accept 6 .first grid311_0 :=
  ⟨⟨56,86,183⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
