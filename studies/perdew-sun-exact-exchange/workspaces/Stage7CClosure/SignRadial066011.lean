import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignColumns066003
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0066 : Job table066 :=
  ⟨Adaptive.basis0148, some columns066_014, values066% Adaptive.basis0148, 0, (0,0,1), 840295365545899174143206, 1937, [(slice066_001_0, false)]⟩
theorem ok066_0066 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0066 = true := by decide +kernel

def job066_0067 : Job table066 :=
  ⟨Adaptive.basis0249, some columns066_014, values066% Adaptive.basis0249, 0, (0,0,1), 18365731434053562236074112, 1938, [(slice066_001_0, false)]⟩
theorem ok066_0067 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0067 = true := by decide +kernel

def job066_0068 : Job table066 :=
  ⟨Adaptive.basis0250, some columns066_014, values066% Adaptive.basis0250, 0, (0,0,1), 31642018189901246264312265, 1939, [(slice066_001_0, false)]⟩
theorem ok066_0068 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0068 = true := by decide +kernel

def job066_0069 : Job table066 :=
  ⟨Adaptive.basis0251, some columns066_014, values066% Adaptive.basis0251, 0, (0,0,1), 43501594567173606351475534, 1939, [(slice066_001_0, false)]⟩
theorem ok066_0069 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0069 = true := by decide +kernel

def job066_0070 : Job table066 :=
  ⟨Adaptive.basis0252, some columns066_015, values066% Adaptive.basis0252, 0, (0,0,1), 54044379747627970747091344, 1940, [(slice066_001_0, false)]⟩
theorem ok066_0070 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0070 = true := by decide +kernel

def job066_0071 : Job table066 :=
  ⟨Adaptive.basis0253, some columns066_015, values066% Adaptive.basis0253, 0, (0,0,1), 66918335182322857001915227, 1941, [(slice066_001_0, false)]⟩
theorem ok066_0071 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0071 = true := by decide +kernel


end Stage7C.Sign
