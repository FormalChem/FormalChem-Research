import Coeffs113_1
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check26_113_1 : Accept 26 6 113 .second grid113_1 :=
  ⟨1, ⟨32,62,266⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct,.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check27_113_1 : Accept 27 6 113 .second grid113_1 :=
  ⟨1, ⟨33,63,269⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check28_113_1 : Accept 28 6 113 .second grid113_1 :=
  ⟨1, ⟨34,64,272⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct⟩))), by decide,
    by decide +kernel⟩

theorem check29_113_1 : Accept 29 6 113 .second grid113_1 :=
  ⟨1, ⟨35,65,275⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf (.fork .leaf .leaf))),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.direct,.direct⟩))), by decide,
    by decide +kernel⟩

theorem check31_113_1 : Accept 31 7 113 .second grid113_1 :=
  ⟨1, ⟨37,72,281⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check32_113_1 : Accept 32 7 113 .second grid113_1 :=
  ⟨1, ⟨38,73,284⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check33_113_1 : Accept 33 7 113 .second grid113_1 :=
  ⟨1, ⟨39,74,287⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check34_113_1 : Accept 34 7 113 .second grid113_1 :=
  ⟨1, ⟨40,75,290⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
