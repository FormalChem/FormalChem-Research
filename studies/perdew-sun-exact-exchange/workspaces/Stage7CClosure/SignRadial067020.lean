import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0120 : Job table067 :=
  ⟨Adaptive.basis0070, some columns067_028, values067% Adaptive.basis0070, 0, (0,0,1), 83855014611128315872826900, 1969, [(slice067_001_0, false)]⟩
theorem ok067_0120 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0120 = true := by decide +kernel

def job067_0121 : Job table067 :=
  ⟨Adaptive.basis0071, some columns067_028, values067% Adaptive.basis0071, 0, (0,0,1), 85423804313850461974614474, 1970, [(slice067_001_0, false)]⟩
theorem ok067_0121 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0121 = true := by decide +kernel

def job067_0122 : Job table067 :=
  ⟨Adaptive.basis0072, some columns067_028, values067% Adaptive.basis0072, 0, (0,0,1), 86848827062253599402664176, 1970, [(slice067_001_0, false)]⟩
theorem ok067_0122 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0122 = true := by decide +kernel

def job067_0123 : Job table067 :=
  ⟨Adaptive.basis0073, some columns067_028, values067% Adaptive.basis0073, 0, (0,0,1), 88043006460614819183718434, 1971, [(slice067_001_0, false)]⟩
theorem ok067_0123 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0123 = true := by decide +kernel

def job067_0124 : Job table067 :=
  ⟨Adaptive.basis0074, some columns067_028, values067% Adaptive.basis0074, 0, (0,0,1), 89092726837013389768304625, 1971, [(slice067_001_0, false)]⟩
theorem ok067_0124 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0124 = true := by decide +kernel

def job067_0125 : Job table067 :=
  ⟨Adaptive.basis0075, some columns067_029, values067% Adaptive.basis0075, 0, (0,0,1), 70559855562041800947922144, 1972, [(slice067_001_0, false)]⟩
theorem ok067_0125 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0125 = true := by decide +kernel


end Stage7C.Sign
