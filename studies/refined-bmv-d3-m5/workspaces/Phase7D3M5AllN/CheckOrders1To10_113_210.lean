import Coeffs113_210

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_113_210 : Accept 1 .c210 grid113_210 :=
  ⟨⟨6,6,49⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_113_210 : Accept 2 .c210 grid113_210 :=
  ⟨⟨11,11,59⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_113_210 : Accept 3 .c210 grid113_210 :=
  ⟨⟨16,16,69⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_113_210 : Accept 4 .c210 grid113_210 :=
  ⟨⟨21,21,79⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_113_210 : Accept 5 .c210 grid113_210 :=
  ⟨⟨26,26,89⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_113_210 : Accept 7 .c210 grid113_210 :=
  ⟨⟨36,36,109⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_113_210 : Accept 8 .c210 grid113_210 :=
  ⟨⟨41,41,119⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_113_210 : Accept 9 .c210 grid113_210 :=
  ⟨⟨46,46,129⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_113_210 : Accept 10 .c210 grid113_210 :=
  ⟨⟨51,51,139⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
