import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignColumns066004
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0078 : Job table066 :=
  ⟨Adaptive.basis0260, some columns066_017, values066% Adaptive.basis0260, 0, (0,0,1), 56251646867206863781243742, 1946, [(slice066_001_0, false)]⟩
theorem ok066_0078 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0078 = true := by decide +kernel

def job066_0079 : Job table066 :=
  ⟨Adaptive.basis0261, some columns066_017, values066% Adaptive.basis0261, 0, (0,0,1), 60553459792387565896829890, 1947, [(slice066_001_0, false)]⟩
theorem ok066_0079 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0079 = true := by decide +kernel

def job066_0080 : Job table066 :=
  ⟨Adaptive.basis0262, some columns066_018, values066% Adaptive.basis0262, 0, (0,0,1), 48635333278797265956690028, 1948, [(slice066_001_0, false)]⟩
theorem ok066_0080 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0080 = true := by decide +kernel

def job066_0081 : Job table066 :=
  ⟨Adaptive.basis0263, some columns066_018, values066% Adaptive.basis0263, 0, (0,0,1), 56327357812632688201023012, 1948, [(slice066_001_0, false)]⟩
theorem ok066_0081 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0081 = true := by decide +kernel

def job066_0082 : Job table066 :=
  ⟨Adaptive.basis0264, some columns066_019, values066% Adaptive.basis0264, 0, (0,0,1), 62531750226001538877771459, 1949, [(slice066_001_0, false)]⟩
theorem ok066_0082 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0082 = true := by decide +kernel

def job066_0083 : Job table066 :=
  ⟨Adaptive.basis0265, some columns066_019, values066% Adaptive.basis0265, 0, (0,0,1), 71918170767518203851707089, 1950, [(slice066_001_0, false)]⟩
theorem ok066_0083 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0083 = true := by decide +kernel


end Stage7C.Sign
