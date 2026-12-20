import Coeffs131_0
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check26_131_0 : Accept 26 6 131 .first grid131_0 :=
  ⟨1, ⟨32,62,266⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check27_131_0 : Accept 27 6 131 .first grid131_0 :=
  ⟨1, ⟨33,63,269⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check28_131_0 : Accept 28 6 131 .first grid131_0 :=
  ⟨1, ⟨34,64,272⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check29_131_0 : Accept 29 6 131 .first grid131_0 :=
  ⟨1, ⟨35,65,275⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check31_131_0 : Accept 31 7 131 .first grid131_0 :=
  ⟨1, ⟨37,72,281⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check32_131_0 : Accept 32 7 131 .first grid131_0 :=
  ⟨1, ⟨38,73,284⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check33_131_0 : Accept 33 7 131 .first grid131_0 :=
  ⟨1, ⟨39,74,287⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check34_131_0 : Accept 34 7 131 .first grid131_0 :=
  ⟨1, ⟨40,75,290⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
