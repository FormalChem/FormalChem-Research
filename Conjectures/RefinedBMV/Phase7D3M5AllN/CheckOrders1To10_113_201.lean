import Coeffs113_201

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_113_201 : Accept 1 .c201 grid113_201 :=
  ⟨⟨6,6,49⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_113_201 : Accept 2 .c201 grid113_201 :=
  ⟨⟨11,11,59⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_113_201 : Accept 3 .c201 grid113_201 :=
  ⟨⟨16,16,69⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_113_201 : Accept 4 .c201 grid113_201 :=
  ⟨⟨21,21,79⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_113_201 : Accept 5 .c201 grid113_201 :=
  ⟨⟨26,26,89⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_113_201 : Accept 7 .c201 grid113_201 :=
  ⟨⟨36,36,109⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_113_201 : Accept 8 .c201 grid113_201 :=
  ⟨⟨41,41,119⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_113_201 : Accept 9 .c201 grid113_201 :=
  ⟨⟨46,46,129⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_113_201 : Accept 10 .c201 grid113_201 :=
  ⟨⟨51,51,139⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
