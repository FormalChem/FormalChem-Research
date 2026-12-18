import Coeffs221_0
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five45_221_0 : AcceptFive 9 .first grid221_0 :=
  ⟨⟨51,96,206⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
