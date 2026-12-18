import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns066002
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0048 : Job table066 :=
  ⟨Adaptive.basis0232, some columns066_009, values066% Adaptive.basis0232, 0, (0,0,1), 92880879982552888443913898, 1925, [(slice066_001_0, true)]⟩
theorem ok066_0048 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0048 = true := by decide +kernel

def job066_0049 : Job table066 :=
  ⟨Adaptive.basis0233, some columns066_010, values066% Adaptive.basis0233, 0, (0,0,1), 109724981684283263484674492, 1926, [(slice066_001_0, true)]⟩
theorem ok066_0049 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0049 = true := by decide +kernel

def job066_0050 : Job table066 :=
  ⟨Adaptive.basis0234, some columns066_010, values066% Adaptive.basis0234, 0, (0,0,1), 106755685549507855343320185, 1926, [(slice066_001_0, false)]⟩
theorem ok066_0050 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0050 = true := by decide +kernel

def job066_0051 : Job table066 :=
  ⟨Adaptive.basis0235, some columns066_010, values066% Adaptive.basis0235, 0, (0,0,1), 103644122695534073880679348, 1927, [(slice066_001_0, false)]⟩
theorem ok066_0051 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0051 = true := by decide +kernel

def job066_0052 : Job table066 :=
  ⟨Adaptive.basis0505, some columns066_010, values066% Adaptive.basis0505, 0, (0,0,1), 100170763592578996663959187, 1927, [(slice066_001_0, false)]⟩
theorem ok066_0052 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0052 = true := by decide +kernel

def job066_0053 : Job table066 :=
  ⟨Adaptive.basis0506, some columns066_010, values066% Adaptive.basis0506, 0, (0,0,1), 96755187262267417131685414, 1928, [(slice066_001_0, false)]⟩
theorem ok066_0053 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0053 = true := by decide +kernel


end Stage7C.Sign
