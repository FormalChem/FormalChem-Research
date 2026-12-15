import Coeffs131_021
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check36_131_021 : Accept 36 8 131 .c021 grid131_021 :=
  ⟨1, ⟨37,37,202⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check37_131_021 : Accept 37 8 131 .c021 grid131_021 :=
  ⟨1, ⟨38,38,204⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check38_131_021 : Accept 38 8 131 .c021 grid131_021 :=
  ⟨1, ⟨39,39,206⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check39_131_021 : Accept 39 8 131 .c021 grid131_021 :=
  ⟨1, ⟨40,40,208⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check41_131_021 : Accept 41 9 131 .c021 grid131_021 :=
  ⟨1, ⟨42,42,212⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check42_131_021 : Accept 42 9 131 .c021 grid131_021 :=
  ⟨1, ⟨43,43,214⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check43_131_021 : Accept 43 9 131 .c021 grid131_021 :=
  ⟨1, ⟨44,44,216⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check44_131_021 : Accept 44 9 131 .c021 grid131_021 :=
  ⟨1, ⟨45,45,218⟩,
    (.binary ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
