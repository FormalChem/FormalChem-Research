import Coeffs221_0
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check36_221_0 : Accept 36 8 221 .first grid221_0 :=
  ⟨1, ⟨42,82,296⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check37_221_0 : Accept 37 8 221 .first grid221_0 :=
  ⟨1, ⟨43,83,299⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check38_221_0 : Accept 38 8 221 .first grid221_0 :=
  ⟨1, ⟨44,84,302⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check39_221_0 : Accept 39 8 221 .first grid221_0 :=
  ⟨1, ⟨45,85,305⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check41_221_0 : Accept 41 9 221 .first grid221_0 :=
  ⟨1, ⟨47,92,311⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf (.fork .leaf .leaf)))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check42_221_0 : Accept 42 9 221 .first grid221_0 :=
  ⟨1, ⟨48,93,314⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check43_221_0 : Accept 43 9 221 .first grid221_0 :=
  ⟨1, ⟨49,94,317⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

theorem check44_221_0 : Accept 44 9 221 .first grid221_0 :=
  ⟨1, ⟨50,95,320⟩,
    (.binary ⟨.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct,.direct,.direct⟩), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
