import Coeffs131_021
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five45_131_021 : AcceptFive 9 .c021 grid131_021 :=
  ⟨⟨46,46,137⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
