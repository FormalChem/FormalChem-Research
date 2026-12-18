import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns067001
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0030 : Job table067 :=
  ⟨radial0113, some columns067_004, values067% radial0113, 0, (0,0,1), 4393097998794823281858835432, 1896, [(slice067_001_0, true)]⟩
theorem ok067_0030 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0030 = true := by decide +kernel

def job067_0031 : Job table067 :=
  ⟨radial0114, some columns067_004, values067% radial0114, 0, (0,0,1), 4180257704999053979977541583, 1898, [(slice067_001_0, true)]⟩
theorem ok067_0031 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0031 = true := by decide +kernel

def job067_0032 : Job table067 :=
  ⟨radial0115, some columns067_004, values067% radial0115, 0, (0,0,1), 3909211886287503166739116326, 1899, [(slice067_001_0, true)]⟩
theorem ok067_0032 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0032 = true := by decide +kernel

def job067_0033 : Job table067 :=
  ⟨radial0078, some columns067_004, values067% radial0078, 0, (0,0,1), 1436298373993990848429539377, 1900, [(slice067_001_0, false)]⟩
theorem ok067_0033 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0033 = true := by decide +kernel

def job067_0034 : Job table067 :=
  ⟨radial0079, some columns067_005, values067% radial0079, 0, (0,0,1), 1372031729765035134570808065, 1903, [(slice067_001_0, false)]⟩
theorem ok067_0034 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0034 = true := by decide +kernel

def job067_0035 : Job table067 :=
  ⟨radial0080, some columns067_005, values067% radial0080, 0, (0,0,1), 1520424640898201189362211916, 1906, [(slice067_001_0, false)]⟩
theorem ok067_0035 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0035 = true := by decide +kernel


end Stage7C.Sign
