import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0126 : Job table063 :=
  ⟨Adaptive.basis0129, some columns063_000, values063% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice063_001_0, false)]⟩
theorem ok063_0126 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0126 = true := by decide +kernel

def job063_0127 : Job table063 :=
  ⟨Adaptive.basis0344, some columns063_000, values063% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice063_001_0, false)]⟩
theorem ok063_0127 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0127 = true := by decide +kernel

def job063_0128 : Job table063 :=
  ⟨Adaptive.basis0221, some columns063_000, values063% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice063_001_0, false)]⟩
theorem ok063_0128 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0128 = true := by decide +kernel

def job063_0129 : Job table063 :=
  ⟨Adaptive.basis0345, some columns063_000, values063% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice063_001_0, false)]⟩
theorem ok063_0129 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0129 = true := by decide +kernel

def job063_0130 : Job table063 :=
  ⟨Adaptive.basis0491, some columns063_000, values063% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice063_001_0, false)]⟩
theorem ok063_0130 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0130 = true := by decide +kernel

def job063_0131 : Job table063 :=
  ⟨Adaptive.basis0222, some columns063_000, values063% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice063_001_0, false)]⟩
theorem ok063_0131 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0131 = true := by decide +kernel


end Stage7C.Sign
