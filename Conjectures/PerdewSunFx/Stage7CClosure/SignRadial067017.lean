import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.SignColumns067006
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0102 : Job table067 :=
  ⟨Adaptive.basis0158, some columns067_024, values067% Adaptive.basis0158, 0, (0,0,1), 40735879158419480468196492, 1959, [(slice067_001_0, false)]⟩
theorem ok067_0102 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0102 = true := by decide +kernel

def job067_0103 : Job table067 :=
  ⟨Adaptive.basis0159, some columns067_024, values067% Adaptive.basis0159, 0, (0,0,1), 45624026190996223319798830, 1959, [(slice067_001_0, false)]⟩
theorem ok067_0103 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0103 = true := by decide +kernel

def job067_0104 : Job table067 :=
  ⟨Adaptive.basis0160, some columns067_024, values067% Adaptive.basis0160, 0, (0,0,1), 49942501125407341758469390, 1960, [(slice067_001_0, false)]⟩
theorem ok067_0104 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0104 = true := by decide +kernel

def job067_0105 : Job table067 :=
  ⟨Adaptive.basis0161, some columns067_025, values067% Adaptive.basis0161, 0, (0,0,1), 53340646393312503643397354, 1960, [(slice067_001_0, false)]⟩
theorem ok067_0105 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0105 = true := by decide +kernel

def job067_0106 : Job table067 :=
  ⟨Adaptive.basis0162, some columns067_025, values067% Adaptive.basis0162, 0, (0,0,1), 56508743243304479518371734, 1961, [(slice067_001_0, false)]⟩
theorem ok067_0106 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0106 = true := by decide +kernel

def job067_0107 : Job table067 :=
  ⟨Adaptive.basis0163, some columns067_025, values067% Adaptive.basis0163, 0, (0,0,1), 56409082892200142392040236, 1962, [(slice067_001_0, false)]⟩
theorem ok067_0107 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0107 = true := by decide +kernel


end Stage7C.Sign
