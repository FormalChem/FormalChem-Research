import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.SignColumns063002
import Stage7CClosure.SignColumns063003
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0036 : Job table063 :=
  ⟨Adaptive.basis0239, some columns063_011, values063% Adaptive.basis0239, 0, (0,0,1), 56806515308490533700950998, 1931, [(slice063_001_0, false)]⟩
theorem ok063_0036 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0036 = true := by decide +kernel

def job063_0037 : Job table063 :=
  ⟨Adaptive.basis0240, some columns063_011, values063% Adaptive.basis0240, 0, (0,0,1), 58555302441744346641252932, 1932, [(slice063_001_0, false)]⟩
theorem ok063_0037 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0037 = true := by decide +kernel

def job063_0038 : Job table063 :=
  ⟨Adaptive.basis0241, some columns063_012, values063% Adaptive.basis0241, 0, (0,0,1), 54706204279604292600778613, 1933, [(slice063_001_0, false)]⟩
theorem ok063_0038 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0038 = true := by decide +kernel

def job063_0039 : Job table063 :=
  ⟨Adaptive.basis0242, some columns063_012, values063% Adaptive.basis0242, 0, (0,0,1), 63214049336568253646967051, 1933, [(slice063_001_0, false)]⟩
theorem ok063_0039 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0039 = true := by decide +kernel

def job063_0040 : Job table063 :=
  ⟨Adaptive.basis0145, some columns063_013, values063% Adaptive.basis0145, 0, (0,0,1), 63428891030126587494826923, 1934, [(slice063_001_0, false)]⟩
theorem ok063_0040 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0040 = true := by decide +kernel

def job063_0041 : Job table063 :=
  ⟨Adaptive.basis0146, some columns063_013, values063% Adaptive.basis0146, 0, (0,0,1), 69128076615470233202176473, 1935, [(slice063_001_0, false)]⟩
theorem ok063_0041 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0041 = true := by decide +kernel


end Stage7C.Sign
