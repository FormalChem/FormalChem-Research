import Coeffs221_0
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check46_221_0 : Accept 46 10 221 .first grid221_0 :=
  ⟨1, ⟨52,102,326⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check47_221_0 : Accept 47 10 221 .first grid221_0 :=
  ⟨1, ⟨53,103,329⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check48_221_0 : Accept 48 10 221 .first grid221_0 :=
  ⟨1, ⟨54,104,332⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check49_221_0 : Accept 49 10 221 .first grid221_0 :=
  ⟨1, ⟨55,105,335⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
