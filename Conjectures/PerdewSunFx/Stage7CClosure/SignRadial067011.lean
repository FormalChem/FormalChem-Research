import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns067003
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0066 : Job table067 :=
  ⟨Adaptive.basis0377, some columns067_012, values067% Adaptive.basis0377, 0, (0,0,1), 49834798577527150083798750, 1933, [(slice067_001_0, false)]⟩
theorem ok067_0066 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0066 = true := by decide +kernel

def job067_0067 : Job table067 :=
  ⟨Adaptive.basis0378, some columns067_012, values067% Adaptive.basis0378, 0, (0,0,1), 54719506938716968985040993, 1933, [(slice067_001_0, false)]⟩
theorem ok067_0067 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0067 = true := by decide +kernel

def job067_0068 : Job table067 :=
  ⟨Adaptive.basis0379, some columns067_012, values067% Adaptive.basis0379, 0, (0,0,1), 15024001105633824892512377, 1933, [(slice067_001_0, false)]⟩
theorem ok067_0068 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0068 = true := by decide +kernel

def job067_0069 : Job table067 :=
  ⟨radial0090, some columns067_013, values067% radial0090, 0, (0,0,1), 25749366516754629363583961, 1934, [(slice067_001_0, false)]⟩
theorem ok067_0069 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0069 = true := by decide +kernel

def job067_0070 : Job table067 :=
  ⟨radial0091, some columns067_013, values067% radial0091, 0, (0,0,1), 30030136270626580190229360, 1935, [(slice067_001_0, false)]⟩
theorem ok067_0070 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0070 = true := by decide +kernel

def job067_0071 : Job table067 :=
  ⟨radial0092, some columns067_014, values067% radial0092, 0, (0,0,1), 11120547271646055725421628, 1936, [(slice067_001_0, false)]⟩
theorem ok067_0071 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0071 = true := by decide +kernel


end Stage7C.Sign
