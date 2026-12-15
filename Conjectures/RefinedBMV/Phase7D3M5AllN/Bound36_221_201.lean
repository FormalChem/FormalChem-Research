import Coeffs221_201
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check36_221_201 : Accept 36 8 221 .c201 grid221_201 :=
  ⟨1, ⟨37,37,202⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check37_221_201 : Accept 37 8 221 .c201 grid221_201 :=
  ⟨1, ⟨38,38,204⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check38_221_201 : Accept 38 8 221 .c201 grid221_201 :=
  ⟨1, ⟨39,39,206⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check39_221_201 : Accept 39 8 221 .c201 grid221_201 :=
  ⟨1, ⟨40,40,208⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check41_221_201 : Accept 41 9 221 .c201 grid221_201 :=
  ⟨1, ⟨42,42,212⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check42_221_201 : Accept 42 9 221 .c201 grid221_201 :=
  ⟨1, ⟨43,43,214⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check43_221_201 : Accept 43 9 221 .c201 grid221_201 :=
  ⟨1, ⟨44,44,216⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check44_221_201 : Accept 44 9 221 .c201 grid221_201 :=
  ⟨1, ⟨45,45,218⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
