import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0132 : Job table067 :=
  ⟨Adaptive.basis0082, some columns067_029, values067% Adaptive.basis0082, 0, (0,0,1), 94264283603914929771536559, 1975, [(slice067_001_0, false)]⟩
theorem ok067_0132 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0132 = true := by decide +kernel

def job067_0133 : Job table067 :=
  ⟨radial0041, some columns067_029, values067% radial0041, 0, (0,0,1), 5110587159223363317456671, 1976, [(slice067_001_0, false)]⟩
theorem ok067_0133 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0133 = true := by decide +kernel

def job067_0134 : Job table067 :=
  ⟨Adaptive.basis0085, some columns067_030, values067% Adaptive.basis0085, 0, (0,0,1), 88555296307088094425323335, 1977, [(slice067_001_0, false)]⟩
theorem ok067_0134 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0134 = true := by decide +kernel

def job067_0135 : Job table067 :=
  ⟨Adaptive.basis0086, some columns067_030, values067% Adaptive.basis0086, 0, (0,0,1), 94233113128443064967852646, 1977, [(slice067_001_0, false)]⟩
theorem ok067_0135 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0135 = true := by decide +kernel

def job067_0136 : Job table067 :=
  ⟨Adaptive.basis0087, some columns067_030, values067% Adaptive.basis0087, 0, (0,0,1), 99417208651292412944150841, 1978, [(slice067_001_0, false)]⟩
theorem ok067_0136 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0136 = true := by decide +kernel

def job067_0137 : Job table067 :=
  ⟨Adaptive.basis0088, some columns067_030, values067% Adaptive.basis0088, 0, (0,0,1), 104147503005796304362297710, 1978, [(slice067_001_0, false)]⟩
theorem ok067_0137 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0137 = true := by decide +kernel


end Stage7C.Sign
