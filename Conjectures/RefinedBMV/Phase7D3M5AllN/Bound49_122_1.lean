import Coeffs122_1
import EnvelopeCore

namespace RefinedBMV.Phase7H.Envelope
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem check46_122_1 : Accept 46 10 122 .second grid122_1 :=
  ⟨1, ⟨52,102,326⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check47_122_1 : Accept 47 10 122 .second grid122_1 :=
  ⟨1, ⟨53,103,329⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check48_122_1 : Accept 48 10 122 .second grid122_1 :=
  ⟨1, ⟨54,104,332⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

theorem check49_122_1 : Accept 49 10 122 .second grid122_1 :=
  ⟨1, ⟨55,105,335⟩,
    (.patch .sum (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.fork (.leaf ⟨.direct,.direct,.direct,.direct,.direct,.direct⟩) (.leaf ⟨.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf .leaf),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf (.fork .leaf .leaf)),.split 1 1 (.fork .leaf .leaf),.direct⟩)))), by decide,
    by decide +kernel⟩

end RefinedBMV.Phase7H.Envelope
