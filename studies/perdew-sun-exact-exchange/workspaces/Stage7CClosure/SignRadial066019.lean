import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0114 : Job table066 :=
  ⟨Adaptive.basis0070, some columns066_028, values066% Adaptive.basis0070, 0, (0,0,1), 86832908696427591933107473, 1969, [(slice066_001_0, false)]⟩
theorem ok066_0114 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0114 = true := by decide +kernel

def job066_0115 : Job table066 :=
  ⟨Adaptive.basis0071, some columns066_028, values066% Adaptive.basis0071, 0, (0,0,1), 87941141391895983847620992, 1970, [(slice066_001_0, false)]⟩
theorem ok066_0115 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0115 = true := by decide +kernel

def job066_0116 : Job table066 :=
  ⟨Adaptive.basis0072, some columns066_028, values066% Adaptive.basis0072, 0, (0,0,1), 88955439971338314965373695, 1970, [(slice066_001_0, false)]⟩
theorem ok066_0116 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0116 = true := by decide +kernel

def job066_0117 : Job table066 :=
  ⟨Adaptive.basis0073, some columns066_028, values066% Adaptive.basis0073, 0, (0,0,1), 89879987712327148560915631, 1971, [(slice066_001_0, false)]⟩
theorem ok066_0117 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0117 = true := by decide +kernel

def job066_0118 : Job table066 :=
  ⟨Adaptive.basis0074, some columns066_028, values066% Adaptive.basis0074, 0, (0,0,1), 90720576869509888166252352, 1971, [(slice066_001_0, false)]⟩
theorem ok066_0118 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0118 = true := by decide +kernel

def job066_0119 : Job table066 :=
  ⟨Adaptive.basis0075, some columns066_029, values066% Adaptive.basis0075, 0, (0,0,1), 73654153954819455573851971, 1972, [(slice066_001_0, false)]⟩
theorem ok066_0119 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0119 = true := by decide +kernel


end Stage7C.Sign
