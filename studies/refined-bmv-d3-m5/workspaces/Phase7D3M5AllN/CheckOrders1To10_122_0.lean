import Coeffs122_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_122_0 : Accept 1 .first grid122_0 :=
  ⟨⟨31,36,110⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_122_0 : Accept 2 .first grid122_0 :=
  ⟨⟨36,46,125⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_122_0 : Accept 3 .first grid122_0 :=
  ⟨⟨41,56,140⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_122_0 : Accept 4 .first grid122_0 :=
  ⟨⟨46,66,155⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_122_0 : Accept 5 .first grid122_0 :=
  ⟨⟨51,76,170⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_122_0 : Accept 7 .first grid122_0 :=
  ⟨⟨61,96,200⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_122_0 : Accept 8 .first grid122_0 :=
  ⟨⟨66,106,215⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_122_0 : Accept 9 .first grid122_0 :=
  ⟨⟨71,116,230⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_122_0 : Accept 10 .first grid122_0 :=
  ⟨⟨76,126,245⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
