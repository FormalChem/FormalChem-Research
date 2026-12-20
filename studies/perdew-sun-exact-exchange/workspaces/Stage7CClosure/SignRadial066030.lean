import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0180 : Job table066 :=
  ⟨Adaptive.basis0491, some columns066_000, values066% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice066_001_0, false)]⟩
theorem ok066_0180 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0180 = true := by decide +kernel

def job066_0181 : Job table066 :=
  ⟨Adaptive.basis0222, some columns066_000, values066% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice066_001_0, false)]⟩
theorem ok066_0181 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0181 = true := by decide +kernel

def job066_0182 : Job table066 :=
  ⟨Adaptive.basis0132, some columns066_000, values066% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice066_001_0, false)]⟩
theorem ok066_0182 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0182 = true := by decide +kernel

def job066_0183 : Job table066 :=
  ⟨Adaptive.basis0133, some columns066_000, values066% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice066_001_0, false)]⟩
theorem ok066_0183 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0183 = true := by decide +kernel

def job066_0184 : Job table066 :=
  ⟨Adaptive.basis0346, some columns066_000, values066% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice066_001_0, false)]⟩
theorem ok066_0184 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0184 = true := by decide +kernel

def job066_0185 : Job table066 :=
  ⟨Adaptive.basis0134, some columns066_000, values066% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice066_001_0, false)]⟩
theorem ok066_0185 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0185 = true := by decide +kernel


end Stage7C.Sign
