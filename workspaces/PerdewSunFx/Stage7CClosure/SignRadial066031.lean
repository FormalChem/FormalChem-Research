import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0186 : Job table066 :=
  ⟨Adaptive.basis0135, some columns066_000, values066% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice066_001_0, false)]⟩
theorem ok066_0186 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0186 = true := by decide +kernel

def job066_0187 : Job table066 :=
  ⟨Adaptive.basis0492, some columns066_000, values066% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice066_001_0, false)]⟩
theorem ok066_0187 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0187 = true := by decide +kernel

def job066_0188 : Job table066 :=
  ⟨Adaptive.basis0136, some columns066_000, values066% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice066_001_0, false)]⟩
theorem ok066_0188 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0188 = true := by decide +kernel

def job066_0189 : Job table066 :=
  ⟨Adaptive.basis0137, some columns066_000, values066% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice066_001_0, false)]⟩
theorem ok066_0189 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0189 = true := by decide +kernel

def job066_0190 : Job table066 :=
  ⟨Adaptive.basis0138, some columns066_000, values066% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice066_001_0, false)]⟩
theorem ok066_0190 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0190 = true := by decide +kernel

def job066_0191 : Job table066 :=
  ⟨Adaptive.basis0347, some columns066_000, values066% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice066_001_0, false)]⟩
theorem ok066_0191 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0191 = true := by decide +kernel


end Stage7C.Sign
