import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0120 : Job table066 :=
  ⟨Adaptive.basis0076, some columns066_029, values066% Adaptive.basis0076, 0, (0,0,1), 79589859942144468819488017, 1972, [(slice066_001_0, false)]⟩
theorem ok066_0120 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0120 = true := by decide +kernel

def job066_0121 : Job table066 :=
  ⟨Adaptive.basis0077, some columns066_029, values066% Adaptive.basis0077, 0, (0,0,1), 84852411966412171377627821, 1973, [(slice066_001_0, false)]⟩
theorem ok066_0121 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0121 = true := by decide +kernel

def job066_0122 : Job table066 :=
  ⟨Adaptive.basis0078, some columns066_029, values066% Adaptive.basis0078, 0, (0,0,1), 89505289653438540502662847, 1973, [(slice066_001_0, false)]⟩
theorem ok066_0122 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0122 = true := by decide +kernel

def job066_0123 : Job table066 :=
  ⟨Adaptive.basis0079, some columns066_029, values066% Adaptive.basis0079, 0, (0,0,1), 93609741278831702241485806, 1974, [(slice066_001_0, false)]⟩
theorem ok066_0123 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0123 = true := by decide +kernel

def job066_0124 : Job table066 :=
  ⟨Adaptive.basis0080, some columns066_029, values066% Adaptive.basis0080, 0, (0,0,1), 94970183923470880170982248, 1974, [(slice066_001_0, false)]⟩
theorem ok066_0124 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0124 = true := by decide +kernel

def job066_0125 : Job table066 :=
  ⟨Adaptive.basis0081, some columns066_029, values066% Adaptive.basis0081, 0, (0,0,1), 95522093748623806058311735, 1975, [(slice066_001_0, false)]⟩
theorem ok066_0125 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0125 = true := by decide +kernel


end Stage7C.Sign
