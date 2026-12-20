import Coeffs113_0
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check46_113_0 : Accept 46 10 113 .first grid113_0 :=
  ⟨1, ⟨52,102,326⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check47_113_0 : Accept 47 10 113 .first grid113_0 :=
  ⟨1, ⟨53,103,329⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check48_113_0 : Accept 48 10 113 .first grid113_0 :=
  ⟨1, ⟨54,104,332⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check49_113_0 : Accept 49 10 113 .first grid113_0 :=
  ⟨1, ⟨55,105,335⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
