import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns067011
import Stage7CClosure.SignColumns067012
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0168 : Job table067 :=
  ⟨Adaptive.basis0553, some columns067_046, values067% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0168 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0168 = true := by decide +kernel

def job067_0169 : Job table067 :=
  ⟨Adaptive.basis0554, some columns067_047, values067% Adaptive.basis0554, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0169 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0169 = true := by decide +kernel

def job067_0170 : Job table067 :=
  ⟨radial0076, some columns067_048, values067% radial0076, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0170 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0170 = true := by decide +kernel

def job067_0171 : Job table067 :=
  ⟨radial0039, some columns067_048, values067% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0171 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0171 = true := by decide +kernel

def job067_0172 : Job table067 :=
  ⟨Adaptive.basis0624, some columns067_049, values067% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0172 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0172 = true := by decide +kernel

def job067_0173 : Job table067 :=
  ⟨Adaptive.basis0625, some columns067_050, values067% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0173 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0173 = true := by decide +kernel


end Stage7C.Sign
