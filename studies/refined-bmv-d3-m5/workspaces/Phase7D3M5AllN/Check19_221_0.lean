import Coeffs221_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check19_221_0 : Accept 19 .first grid221_0 :=
  ⟨⟨121,216,380⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
