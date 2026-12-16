import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns063012
import Stage7CClosure.SignColumns063013
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0114 : Job table063 :=
  ⟨Adaptive.basis0624, some columns063_048, values063% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0114 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0114 = true := by decide +kernel

def job063_0115 : Job table063 :=
  ⟨Adaptive.basis0625, some columns063_049, values063% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0115 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0115 = true := by decide +kernel

def job063_0116 : Job table063 :=
  ⟨Adaptive.basis0121, some columns063_050, values063% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0116 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0116 = true := by decide +kernel

def job063_0117 : Job table063 :=
  ⟨Adaptive.basis0486, some columns063_051, values063% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0117 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0117 = true := by decide +kernel

def job063_0118 : Job table063 :=
  ⟨Adaptive.basis0559, some columns063_052, values063% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0118 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0118 = true := by decide +kernel

def job063_0119 : Job table063 :=
  ⟨Adaptive.basis0342, some columns063_053, values063% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0119 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0119 = true := by decide +kernel


end Stage7C.Sign
