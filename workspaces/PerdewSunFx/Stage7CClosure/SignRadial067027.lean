import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignColumns067010
import Stage7CClosure.SignColumns067011
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0162 : Job table067 :=
  ⟨radial0106, some columns067_042, values067% radial0106, 0, (0,0,1), 68359538821151836611176038, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0162 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0162 = true := by decide +kernel

def job067_0163 : Job table067 :=
  ⟨radial0107, some columns067_043, values067% radial0107, 0, (0,0,1), 46689242547926890252940563, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0163 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0163 = true := by decide +kernel

def job067_0164 : Job table067 :=
  ⟨radial0099, some columns067_044, values067% radial0099, 0, (0,0,1), 39123423574414826721898535, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0164 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0164 = true := by decide +kernel

def job067_0165 : Job table067 :=
  ⟨radial0108, some columns067_044, values067% radial0108, 0, (0,0,1), 35129426472818860653700710, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0165 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0165 = true := by decide +kernel

def job067_0166 : Job table067 :=
  ⟨radial0100, some columns067_044, values067% radial0100, 0, (0,0,1), 26821898385735616664331878, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0166 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0166 = true := by decide +kernel

def job067_0167 : Job table067 :=
  ⟨radial0038, some columns067_045, values067% radial0038, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0167 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0167 = true := by decide +kernel


end Stage7C.Sign
