import Coeffs221_120

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_221_120 : Accept 1 .c120 grid221_120 :=
  ⟨⟨31,31,113⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check2_221_120 : Accept 2 .c120 grid221_120 :=
  ⟨⟨36,36,123⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check3_221_120 : Accept 3 .c120 grid221_120 :=
  ⟨⟨41,41,133⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check4_221_120 : Accept 4 .c120 grid221_120 :=
  ⟨⟨46,46,143⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check5_221_120 : Accept 5 .c120 grid221_120 :=
  ⟨⟨51,51,153⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check7_221_120 : Accept 7 .c120 grid221_120 :=
  ⟨⟨61,61,173⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check8_221_120 : Accept 8 .c120 grid221_120 :=
  ⟨⟨66,66,183⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork .leaf .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check9_221_120 : Accept 9 .c120 grid221_120 :=
  ⟨⟨71,71,193⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

theorem check10_221_120 : Accept 10 .c120 grid221_120 :=
  ⟨⟨76,76,203⟩,
    (.patch .sum (.leaf ⟨.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.split 1 1 (.fork (.fork (.fork .leaf .leaf) .leaf) .leaf),.direct⟩)),
    by decide +kernel⟩

end RefinedBMV.Phase7H
