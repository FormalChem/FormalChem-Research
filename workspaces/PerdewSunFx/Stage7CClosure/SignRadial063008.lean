import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.SignBasis008
import Stage7CClosure.SignColumns063003
import Stage7CClosure.SignColumns063004
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0048 : Job table063 :=
  ⟨Adaptive.basis0051, some columns063_015, values063% Adaptive.basis0051, 0, (0,0,1), 16149431371615542599327817, 1941, [(slice063_001_0, false)]⟩
theorem ok063_0048 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0048 = true := by decide +kernel

def job063_0049 : Job table063 :=
  ⟨Adaptive.basis0052, some columns063_016, values063% Adaptive.basis0052, 0, (0,0,1), 22250494252507199922076697, 1942, [(slice063_001_0, false)]⟩
theorem ok063_0049 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0049 = true := by decide +kernel

def job063_0050 : Job table063 :=
  ⟨Adaptive.basis0150, some columns063_016, values063% Adaptive.basis0150, 0, (0,0,1), 5059422681053178324614345, 1944, [(slice063_001_0, false)]⟩
theorem ok063_0050 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0050 = true := by decide +kernel

def job063_0051 : Job table063 :=
  ⟨Adaptive.basis0151, some columns063_017, values063% Adaptive.basis0151, 0, (0,0,1), 1721730091289361092784931, 1946, [(slice063_001_0, false)]⟩
theorem ok063_0051 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0051 = true := by decide +kernel

def job063_0052 : Job table063 :=
  ⟨radial0050, some columns063_018, values063% radial0050, 0, (0,0,1), 7331422552181753294075327, 1947, [(slice063_001_0, false)]⟩
theorem ok063_0052 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0052 = true := by decide +kernel

def job063_0053 : Job table063 :=
  ⟨radial0051, some columns063_019, values063% radial0051, 0, (0,0,1), 22510021624074912315131611, 1948, [(slice063_001_0, false)]⟩
theorem ok063_0053 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0053 = true := by decide +kernel


end Stage7C.Sign
