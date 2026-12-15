import Coeffs311_1

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check16_311_1 : Accept 16 .second grid311_1 :=
  ⟨⟨106,186,335⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct⟩))))),
    by
      simp only [checkSlot, patches, Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel⟩

end RefinedBMV.Phase7H
