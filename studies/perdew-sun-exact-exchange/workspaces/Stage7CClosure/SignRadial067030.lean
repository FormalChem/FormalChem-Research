import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0180 : Job table067 :=
  ⟨Adaptive.basis0128, some columns067_000, values067% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice067_001_0, false)]⟩
theorem ok067_0180 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0180 = true := by decide +kernel

def job067_0181 : Job table067 :=
  ⟨Adaptive.basis0129, some columns067_000, values067% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice067_001_0, false)]⟩
theorem ok067_0181 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0181 = true := by decide +kernel

def job067_0182 : Job table067 :=
  ⟨Adaptive.basis0344, some columns067_000, values067% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice067_001_0, false)]⟩
theorem ok067_0182 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0182 = true := by decide +kernel

def job067_0183 : Job table067 :=
  ⟨Adaptive.basis0221, some columns067_000, values067% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice067_001_0, false)]⟩
theorem ok067_0183 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0183 = true := by decide +kernel

def job067_0184 : Job table067 :=
  ⟨Adaptive.basis0345, some columns067_000, values067% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice067_001_0, false)]⟩
theorem ok067_0184 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0184 = true := by decide +kernel

def job067_0185 : Job table067 :=
  ⟨Adaptive.basis0491, some columns067_000, values067% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice067_001_0, false)]⟩
theorem ok067_0185 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0185 = true := by decide +kernel


end Stage7C.Sign
