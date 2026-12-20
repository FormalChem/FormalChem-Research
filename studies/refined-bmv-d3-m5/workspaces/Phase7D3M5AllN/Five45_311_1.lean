import Coeffs311_1
import FiveCore

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 10000000
set_option maxRecDepth 6000

theorem five45_311_1 : AcceptFive 9 .second grid311_1 :=
  ⟨⟨51,96,206⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct⟩)))))),
    by
      simp only [checkSlot, patches, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel⟩

end RefinedBMV.Phase7H
