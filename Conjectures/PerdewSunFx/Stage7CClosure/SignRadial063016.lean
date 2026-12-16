import Stage7CClosure.AdaptiveBasis054
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns063008
import Stage7CClosure.SignColumns063009
import Stage7CClosure.SignColumns063010
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0096 : Job table063 :=
  ⟨Adaptive.basis0326, some columns063_035, values063% Adaptive.basis0326, 0, (0,0,1), 10777345462194075202836260, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0096 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0096 = true := by decide +kernel

def job063_0097 : Job table063 :=
  ⟨Adaptive.basis0457, some columns063_036, values063% Adaptive.basis0457, 0, (0,0,1), 27057625436823675006072922, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0097 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0097 = true := by decide +kernel

def job063_0098 : Job table063 :=
  ⟨Adaptive.basis0458, some columns063_037, values063% Adaptive.basis0458, 0, (0,0,1), 32410630035331546479689102, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0098 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0098 = true := by decide +kernel

def job063_0099 : Job table063 :=
  ⟨Adaptive.basis0459, some columns063_038, values063% Adaptive.basis0459, 0, (0,0,1), 38569102733133285154194715, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0099 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0099 = true := by decide +kernel

def job063_0100 : Job table063 :=
  ⟨Adaptive.basis0460, some columns063_039, values063% Adaptive.basis0460, 0, (0,0,1), 42832848311375192569102505, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0100 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0100 = true := by decide +kernel

def job063_0101 : Job table063 :=
  ⟨radial0046, some columns063_040, values063% radial0046, 0, (0,0,1), 43771311335336117161817364, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0101 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0101 = true := by decide +kernel


end Stage7C.Sign
