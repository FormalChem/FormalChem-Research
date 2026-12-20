import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.SignBasis008
import Stage7CClosure.SignColumns063005
import Stage7CClosure.SignColumns063006
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0060 : Job table063 :=
  ⟨Adaptive.basis0156, some columns063_023, values063% Adaptive.basis0156, 0, (0,0,1), 86938254004259183324470023, 1957, [(slice063_001_0, false)]⟩
theorem ok063_0060 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0060 = true := by decide +kernel

def job063_0061 : Job table063 :=
  ⟨Adaptive.basis0157, some columns063_023, values063% Adaptive.basis0157, 0, (0,0,1), 90144148985708199220263623, 1958, [(slice063_001_0, false)]⟩
theorem ok063_0061 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0061 = true := by decide +kernel

def job063_0062 : Job table063 :=
  ⟨Adaptive.basis0158, some columns063_024, values063% Adaptive.basis0158, 0, (0,0,1), 92877704148947985579622099, 1959, [(slice063_001_0, false)]⟩
theorem ok063_0062 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0062 = true := by decide +kernel

def job063_0063 : Job table063 :=
  ⟨radial0052, some columns063_024, values063% radial0052, 0, (0,0,1), 14206114688762072135040473, 1959, [(slice063_001_0, false)]⟩
theorem ok063_0063 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0063 = true := by decide +kernel

def job063_0064 : Job table063 :=
  ⟨Adaptive.basis0060, some columns063_025, values063% Adaptive.basis0060, 0, (0,0,1), 13908614160044789979325644, 1960, [(slice063_001_0, false)]⟩
theorem ok063_0064 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0064 = true := by decide +kernel

def job063_0065 : Job table063 :=
  ⟨Adaptive.basis0061, some columns063_025, values063% Adaptive.basis0061, 0, (0,0,1), 14175288883841009604938078, 1962, [(slice063_001_0, false)]⟩
theorem ok063_0065 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0065 = true := by decide +kernel


end Stage7C.Sign
