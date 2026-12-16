import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.AdaptiveBasis058
import Stage7CClosure.SignColumns063002
import Stage7CClosure.SignWindows063000
import Stage7CClosure.SignWindows063001
import Stage7CClosure.SignWindows063002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0024 : Job table063 :=
  ⟨Adaptive.basis0042, some columns063_008, values063% Adaptive.basis0042, 0, (0,0,1), 161301087302109741121122523, 1919, [(slice063_001_0, false)]⟩
theorem ok063_0024 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0024 = true := by decide +kernel

def job063_0025 : Job table063 :=
  ⟨Adaptive.basis0351, some columns063_008, values063% Adaptive.basis0351, 0, (0,0,1), 65252304584723055568075493, 1921, [(slice063_001_0, false)]⟩
theorem ok063_0025 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0025 = true := by decide +kernel

def job063_0026 : Job table063 :=
  ⟨Adaptive.basis0352, some columns063_008, values063% Adaptive.basis0352, 0, (0,0,1), 33455924162685948134045513, 1922, [(slice063_001_0, false)]⟩
theorem ok063_0026 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0026 = true := by decide +kernel

def job063_0027 : Job table063 :=
  ⟨Adaptive.basis0228, some columns063_009, values063% Adaptive.basis0228, 0, (0,0,1), 110576371368338226387140154, 1923, [(slice063_001_0, false)]⟩
theorem ok063_0027 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0027 = true := by decide +kernel

def job063_0028 : Job table063 :=
  ⟨Adaptive.basis0229, some columns063_009, values063% Adaptive.basis0229, 0, (0,0,1), 114607725721309625027070205, 1924, [(slice063_001_0, false)]⟩
theorem ok063_0028 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0028 = true := by decide +kernel

def job063_0029 : Job table063 :=
  ⟨Adaptive.basis0142, some columns063_009, values063% Adaptive.basis0142, 0, (0,0,1), 22131356289176240335934367, 1924, [(slice063_000_0, false), (slice063_002_0, false)]⟩
theorem ok063_0029 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0029 = true := by decide +kernel


end Stage7C.Sign
