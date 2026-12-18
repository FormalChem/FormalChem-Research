import Coeffs113_210
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check46_113_210 : Accept 46 10 113 .c210 grid113_210 :=
  ⟨1, ⟨47,47,222⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check47_113_210 : Accept 47 10 113 .c210 grid113_210 :=
  ⟨1, ⟨48,48,224⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check48_113_210 : Accept 48 10 113 .c210 grid113_210 :=
  ⟨1, ⟨49,49,226⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check49_113_210 : Accept 49 10 113 .c210 grid113_210 :=
  ⟨1, ⟨50,50,228⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
