import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns067009
import Stage7CClosure.SignColumns067010
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0156 : Job table067 :=
  ⟨radial0073, some columns067_037, values067% radial0073, 0, (0,0,1), 23278889640481263259872534, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0156 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0156 = true := by decide +kernel

def job067_0157 : Job table067 :=
  ⟨radial0074, some columns067_038, values067% radial0074, 0, (0,0,1), 41986109349496575178402294, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0157 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0157 = true := by decide +kernel

def job067_0158 : Job table067 :=
  ⟨Adaptive.basis0616, some columns067_039, values067% Adaptive.basis0616, 0, (0,0,1), 27490010737010223208670385, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0158 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0158 = true := by decide +kernel

def job067_0159 : Job table067 :=
  ⟨Adaptive.basis0617, some columns067_039, values067% Adaptive.basis0617, 0, (0,0,1), 33006001207921534874809034, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0159 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0159 = true := by decide +kernel

def job067_0160 : Job table067 :=
  ⟨radial0095, some columns067_040, values067% radial0095, 0, (0,0,1), 30148944248413430891723707, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0160 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0160 = true := by decide +kernel

def job067_0161 : Job table067 :=
  ⟨radial0105, some columns067_041, values067% radial0105, 0, (0,0,1), 62252369906822658314413500, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0161 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0161 = true := by decide +kernel


end Stage7C.Sign
