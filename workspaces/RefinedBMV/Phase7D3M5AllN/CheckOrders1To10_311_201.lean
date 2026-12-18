import Coeffs311_201

namespace RefinedBMV.Phase7H

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

theorem check1_311_201 : Accept 1 .c201 grid311_201 :=
  ⟨⟨6,6,49⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check2_311_201 : Accept 2 .c201 grid311_201 :=
  ⟨⟨11,11,59⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check3_311_201 : Accept 3 .c201 grid311_201 :=
  ⟨⟨16,16,69⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check4_311_201 : Accept 4 .c201 grid311_201 :=
  ⟨⟨21,21,79⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check5_311_201 : Accept 5 .c201 grid311_201 :=
  ⟨⟨26,26,89⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check7_311_201 : Accept 7 .c201 grid311_201 :=
  ⟨⟨36,36,109⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check8_311_201 : Accept 8 .c201 grid311_201 :=
  ⟨⟨41,41,119⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check9_311_201 : Accept 9 .c201 grid311_201 :=
  ⟨⟨46,46,129⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

theorem check10_311_201 : Accept 10 .c201 grid311_201 :=
  ⟨⟨51,51,139⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩),
    by decide +kernel⟩

end RefinedBMV.Phase7H
