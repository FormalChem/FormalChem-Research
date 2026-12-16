import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignColumns063001
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0012 : Job table063 :=
  ⟨radial0000, some columns063_001, values063% radial0000, 0, (0,0,1), 108087496426849834299750066558, 1435, [(slice063_001_0, true)]⟩
theorem ok063_0012 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0012 = true := by decide +kernel

def job063_0013 : Job table063 :=
  ⟨Adaptive.basis0010, some columns063_001, values063% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice063_001_0, false)]⟩
theorem ok063_0013 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0013 = true := by decide +kernel

def job063_0014 : Job table063 :=
  ⟨Adaptive.basis0011, some columns063_002, values063% Adaptive.basis0011, 0, (0,0,1), 417505663499763435169804355843, 1761, [(slice063_001_0, true)]⟩
theorem ok063_0014 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0014 = true := by decide +kernel

def job063_0015 : Job table063 :=
  ⟨Adaptive.basis0012, some columns063_003, values063% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice063_001_0, false)]⟩
theorem ok063_0015 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0015 = true := by decide +kernel

def job063_0016 : Job table063 :=
  ⟨Adaptive.basis0496, some columns063_003, values063% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice063_001_0, false)]⟩
theorem ok063_0016 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0016 = true := by decide +kernel

def job063_0017 : Job table063 :=
  ⟨Adaptive.basis0583, some columns063_004, values063% Adaptive.basis0583, 0, (0,0,1), 4201545829204651347363545325, 1895, [(slice063_001_0, true)]⟩
theorem ok063_0017 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0017 = true := by decide +kernel


end Stage7C.Sign
