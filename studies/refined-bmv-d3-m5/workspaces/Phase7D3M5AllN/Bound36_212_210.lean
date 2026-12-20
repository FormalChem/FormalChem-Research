import Coeffs212_210
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check36_212_210 : Accept 36 8 212 .c210 grid212_210 :=
  ⟨1, ⟨37,37,202⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check37_212_210 : Accept 37 8 212 .c210 grid212_210 :=
  ⟨1, ⟨38,38,204⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check38_212_210 : Accept 38 8 212 .c210 grid212_210 :=
  ⟨1, ⟨39,39,206⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check39_212_210 : Accept 39 8 212 .c210 grid212_210 :=
  ⟨1, ⟨40,40,208⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check41_212_210 : Accept 41 9 212 .c210 grid212_210 :=
  ⟨1, ⟨42,42,212⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check42_212_210 : Accept 42 9 212 .c210 grid212_210 :=
  ⟨1, ⟨43,43,214⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check43_212_210 : Accept 43 9 212 .c210 grid212_210 :=
  ⟨1, ⟨44,44,216⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check44_212_210 : Accept 44 9 212 .c210 grid212_210 :=
  ⟨1, ⟨45,45,218⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
