import Coeffs212_021
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check46_212_021 : Accept 46 10 212 .c021 grid212_021 :=
  ⟨1, ⟨47,47,222⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check47_212_021 : Accept 47 10 212 .c021 grid212_021 :=
  ⟨1, ⟨48,48,224⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check48_212_021 : Accept 48 10 212 .c021 grid212_021 :=
  ⟨1, ⟨49,49,226⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check49_212_021 : Accept 49 10 212 .c021 grid212_021 :=
  ⟨1, ⟨50,50,228⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
