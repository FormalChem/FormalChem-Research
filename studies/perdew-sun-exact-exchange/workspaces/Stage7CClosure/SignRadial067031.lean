import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0186 : Job table067 :=
  ⟨Adaptive.basis0222, some columns067_000, values067% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice067_001_0, false)]⟩
theorem ok067_0186 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0186 = true := by decide +kernel

def job067_0187 : Job table067 :=
  ⟨Adaptive.basis0132, some columns067_000, values067% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice067_001_0, false)]⟩
theorem ok067_0187 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0187 = true := by decide +kernel

def job067_0188 : Job table067 :=
  ⟨Adaptive.basis0133, some columns067_000, values067% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice067_001_0, false)]⟩
theorem ok067_0188 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0188 = true := by decide +kernel

def job067_0189 : Job table067 :=
  ⟨Adaptive.basis0346, some columns067_000, values067% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice067_001_0, false)]⟩
theorem ok067_0189 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0189 = true := by decide +kernel

def job067_0190 : Job table067 :=
  ⟨Adaptive.basis0134, some columns067_000, values067% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice067_001_0, false)]⟩
theorem ok067_0190 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0190 = true := by decide +kernel

def job067_0191 : Job table067 :=
  ⟨Adaptive.basis0135, some columns067_000, values067% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice067_001_0, false)]⟩
theorem ok067_0191 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0191 = true := by decide +kernel


end Stage7C.Sign
