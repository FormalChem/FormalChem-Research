import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns066009
import Stage7CClosure.SignColumns066010
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0150 : Job table066 :=
  ⟨radial0072, some columns066_036, values066% radial0072, 0, (0,0,1), 60033427355266338023936686, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0150 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0150 = true := by decide +kernel

def job066_0151 : Job table066 :=
  ⟨radial0073, some columns066_037, values066% radial0073, 0, (0,0,1), 36164702758743750060447563, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0151 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0151 = true := by decide +kernel

def job066_0152 : Job table066 :=
  ⟨radial0074, some columns066_038, values066% radial0074, 0, (0,0,1), 55735223652221054305839752, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0152 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0152 = true := by decide +kernel

def job066_0153 : Job table066 :=
  ⟨Adaptive.basis0616, some columns066_039, values066% Adaptive.basis0616, 0, (0,0,1), 42648576739453088743065686, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0153 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0153 = true := by decide +kernel

def job066_0154 : Job table066 :=
  ⟨Adaptive.basis0617, some columns066_039, values066% Adaptive.basis0617, 0, (0,0,1), 48563790732998265042511323, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0154 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0154 = true := by decide +kernel

def job066_0155 : Job table066 :=
  ⟨radial0095, some columns066_040, values066% radial0095, 0, (0,0,1), 24435796908967202734650346, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0155 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0155 = true := by decide +kernel


end Stage7C.Sign
