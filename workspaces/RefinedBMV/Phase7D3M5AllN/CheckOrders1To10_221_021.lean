import Coeffs221_021

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_221_021 : Accept 1 .c021 grid221_021 :=
  ⟨⟨6,6,49⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_221_021 : Accept 2 .c021 grid221_021 :=
  ⟨⟨11,11,59⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_221_021 : Accept 3 .c021 grid221_021 :=
  ⟨⟨16,16,69⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_221_021 : Accept 4 .c021 grid221_021 :=
  ⟨⟨21,21,79⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_221_021 : Accept 5 .c021 grid221_021 :=
  ⟨⟨26,26,89⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_221_021 : Accept 7 .c021 grid221_021 :=
  ⟨⟨36,36,109⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_221_021 : Accept 8 .c021 grid221_021 :=
  ⟨⟨41,41,119⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_221_021 : Accept 9 .c021 grid221_021 :=
  ⟨⟨46,46,129⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_221_021 : Accept 10 .c021 grid221_021 :=
  ⟨⟨51,51,139⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
