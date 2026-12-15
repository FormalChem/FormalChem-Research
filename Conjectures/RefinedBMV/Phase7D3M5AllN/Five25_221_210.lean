import Coeffs221_210
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five25_221_210 : AcceptFive 5 .c210 grid221_210 :=
  ⟨⟨26,26,97⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
