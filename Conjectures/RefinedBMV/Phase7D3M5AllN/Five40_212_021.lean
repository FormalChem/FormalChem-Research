import Coeffs212_021
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five40_212_021 : AcceptFive 8 .c021 grid212_021 :=
  ⟨⟨41,41,127⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
