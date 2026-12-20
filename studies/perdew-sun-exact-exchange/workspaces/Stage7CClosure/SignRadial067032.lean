import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0192 : Job table067 :=
  ⟨Adaptive.basis0492, some columns067_000, values067% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice067_001_0, false)]⟩
theorem ok067_0192 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0192 = true := by decide +kernel

def job067_0193 : Job table067 :=
  ⟨Adaptive.basis0136, some columns067_000, values067% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice067_001_0, false)]⟩
theorem ok067_0193 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0193 = true := by decide +kernel

def job067_0194 : Job table067 :=
  ⟨Adaptive.basis0137, some columns067_000, values067% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice067_001_0, false)]⟩
theorem ok067_0194 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0194 = true := by decide +kernel

def job067_0195 : Job table067 :=
  ⟨Adaptive.basis0138, some columns067_000, values067% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice067_001_0, false)]⟩
theorem ok067_0195 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0195 = true := by decide +kernel

def job067_0196 : Job table067 :=
  ⟨Adaptive.basis0347, some columns067_000, values067% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice067_001_0, false)]⟩
theorem ok067_0196 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0196 = true := by decide +kernel

def job067_0197 : Job table067 :=
  ⟨Adaptive.basis0139, some columns067_000, values067% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice067_001_0, false)]⟩
theorem ok067_0197 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0197 = true := by decide +kernel


end Stage7C.Sign
