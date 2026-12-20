import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignColumns063007
import Stage7CClosure.SignColumns063008
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0090 : Job table063 :=
  ⟨Adaptive.basis0609, some columns063_031, values063% Adaptive.basis0609, 0, (0,0,1), 103809248888275487226644761, 1985, [(slice063_001_0, false)]⟩
theorem ok063_0090 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0090 = true := by decide +kernel

def job063_0091 : Job table063 :=
  ⟨Adaptive.basis0452, some columns063_031, values063% Adaptive.basis0452, 0, (0,0,1), 13621119761046084117462397, 1985, [(slice063_001_0, false)]⟩
theorem ok063_0091 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0091 = true := by decide +kernel

def job063_0092 : Job table063 :=
  ⟨Adaptive.basis0453, some columns063_032, values063% Adaptive.basis0453, 0, (0,0,1), 10715703160302990495404135, 1987, [(slice063_001_0, false)]⟩
theorem ok063_0092 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0092 = true := by decide +kernel

def job063_0093 : Job table063 :=
  ⟨Adaptive.basis0454, some columns063_033, values063% Adaptive.basis0454, 0, (0,0,1), 55689832478341460440546557, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0093 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0093 = true := by decide +kernel

def job063_0094 : Job table063 :=
  ⟨Adaptive.basis0549, some columns063_034, values063% Adaptive.basis0549, 0, (0,0,1), 78679960323755135765414020, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0094 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0094 = true := by decide +kernel

def job063_0095 : Job table063 :=
  ⟨Adaptive.basis0550, some columns063_034, values063% Adaptive.basis0550, 0, (0,0,1), 90252791794253489755227832, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0095 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0095 = true := by decide +kernel


end Stage7C.Sign
