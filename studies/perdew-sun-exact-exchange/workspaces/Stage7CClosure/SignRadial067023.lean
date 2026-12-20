import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0138 : Job table067 :=
  ⟨Adaptive.basis0089, some columns067_030, values067% Adaptive.basis0089, 0, (0,0,1), 24198255609984927328720470, 1979, [(slice067_001_0, false)]⟩
theorem ok067_0138 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0138 = true := by decide +kernel

def job067_0139 : Job table067 :=
  ⟨Adaptive.basis0090, some columns067_030, values067% Adaptive.basis0090, 0, (0,0,1), 44073291407720508082070260, 1980, [(slice067_001_0, false)]⟩
theorem ok067_0139 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0139 = true := by decide +kernel

def job067_0140 : Job table067 :=
  ⟨Adaptive.basis0091, some columns067_030, values067% Adaptive.basis0091, 0, (0,0,1), 51790562321246916608312952, 1981, [(slice067_001_0, false)]⟩
theorem ok067_0140 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0140 = true := by decide +kernel

def job067_0141 : Job table067 :=
  ⟨radial0044, some columns067_031, values067% radial0044, 0, (0,0,1), 26926837218149155988460079, 1982, [(slice067_001_0, false)]⟩
theorem ok067_0141 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0141 = true := by decide +kernel

def job067_0142 : Job table067 :=
  ⟨radial0045, some columns067_031, values067% radial0045, 0, (0,0,1), 51293562389400701244347789, 1983, [(slice067_001_0, false)]⟩
theorem ok067_0142 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0142 = true := by decide +kernel

def job067_0143 : Job table067 :=
  ⟨Adaptive.basis0608, some columns067_031, values067% Adaptive.basis0608, 0, (0,0,1), 69564047060370460004813174, 1984, [(slice067_001_0, false)]⟩
theorem ok067_0143 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0143 = true := by decide +kernel


end Stage7C.Sign
