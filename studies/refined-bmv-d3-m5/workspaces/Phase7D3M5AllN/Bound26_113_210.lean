import Coeffs113_210
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check26_113_210 : Accept 26 6 113 .c210 grid113_210 :=
  ⟨1, ⟨27,27,182⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check27_113_210 : Accept 27 6 113 .c210 grid113_210 :=
  ⟨1, ⟨28,28,184⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check28_113_210 : Accept 28 6 113 .c210 grid113_210 :=
  ⟨1, ⟨29,29,186⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check29_113_210 : Accept 29 6 113 .c210 grid113_210 :=
  ⟨1, ⟨30,30,188⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check31_113_210 : Accept 31 7 113 .c210 grid113_210 :=
  ⟨1, ⟨32,32,192⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check32_113_210 : Accept 32 7 113 .c210 grid113_210 :=
  ⟨1, ⟨33,33,194⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check33_113_210 : Accept 33 7 113 .c210 grid113_210 :=
  ⟨1, ⟨34,34,196⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check34_113_210 : Accept 34 7 113 .c210 grid113_210 :=
  ⟨1, ⟨35,35,198⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
