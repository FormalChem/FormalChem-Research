import Coeffs311_0

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_311_0 : Accept 1 .first grid311_0 :=
  ⟨⟨31,36,110⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_311_0 : Accept 2 .first grid311_0 :=
  ⟨⟨36,46,125⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_311_0 : Accept 3 .first grid311_0 :=
  ⟨⟨41,56,140⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_311_0 : Accept 4 .first grid311_0 :=
  ⟨⟨46,66,155⟩,
    (.binary ⟨.split 1 1 (.fork .leaf .leaf),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_311_0 : Accept 5 .first grid311_0 :=
  ⟨⟨51,76,170⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_311_0 : Accept 7 .first grid311_0 :=
  ⟨⟨61,96,200⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_311_0 : Accept 8 .first grid311_0 :=
  ⟨⟨66,106,215⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_311_0 : Accept 9 .first grid311_0 :=
  ⟨⟨71,116,230⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_311_0 : Accept 10 .first grid311_0 :=
  ⟨⟨76,126,245⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
