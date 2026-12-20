import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignColumns067001
import Stage7CClosure.SignColumns067002
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0036 : Job table067 :=
  ⟨radial0081, some columns067_005, values067% radial0081, 0, (0,0,1), 1363287588144239610097683426, 1908, [(slice067_001_0, false)]⟩
theorem ok067_0036 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0036 = true := by decide +kernel

def job067_0037 : Job table067 :=
  ⟨radial0065, some columns067_006, values067% radial0065, 0, (0,0,1), 727842423156898223713790194, 1910, [(slice067_001_0, false)]⟩
theorem ok067_0037 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0037 = true := by decide +kernel

def job067_0038 : Job table067 :=
  ⟨radial0066, some columns067_006, values067% radial0066, 0, (0,0,1), 775192399950807949032214099, 1913, [(slice067_001_0, false)]⟩
theorem ok067_0038 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0038 = true := by decide +kernel

def job067_0039 : Job table067 :=
  ⟨radial0048, some columns067_007, values067% radial0048, 0, (0,0,1), 486797661647178901389100784, 1915, [(slice067_001_0, true)]⟩
theorem ok067_0039 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0039 = true := by decide +kernel

def job067_0040 : Job table067 :=
  ⟨radial0082, some columns067_007, values067% radial0082, 0, (0,0,1), 786039290508533895896628471, 1917, [(slice067_001_0, true)]⟩
theorem ok067_0040 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0040 = true := by decide +kernel

def job067_0041 : Job table067 :=
  ⟨radial0083, some columns067_008, values067% radial0083, 0, (0,0,1), 515584843081700215029332633, 1918, [(slice067_001_0, true)]⟩
theorem ok067_0041 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0041 = true := by decide +kernel


end Stage7C.Sign
