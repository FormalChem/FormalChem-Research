import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignColumns066002
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0042 : Job table066 :=
  ⟨radial0069, some columns066_008, values066% radial0069, 0, (0,0,1), 71233582669392929868783503, 1922, [(slice066_001_0, true)]⟩
theorem ok066_0042 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0042 = true := by decide +kernel

def job066_0043 : Job table066 :=
  ⟨radial0070, some columns066_008, values066% radial0070, 0, (0,0,1), 73949722139700532122571054, 1923, [(slice066_001_0, true)]⟩
theorem ok066_0043 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0043 = true := by decide +kernel

def job066_0044 : Job table066 :=
  ⟨Adaptive.basis0228, some columns066_009, values066% Adaptive.basis0228, 0, (0,0,1), 52853536518906298628395562, 1923, [(slice066_001_0, true)]⟩
theorem ok066_0044 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0044 = true := by decide +kernel

def job066_0045 : Job table066 :=
  ⟨Adaptive.basis0229, some columns066_009, values066% Adaptive.basis0229, 0, (0,0,1), 61819030809741850560673012, 1924, [(slice066_001_0, true)]⟩
theorem ok066_0045 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0045 = true := by decide +kernel

def job066_0046 : Job table066 :=
  ⟨Adaptive.basis0230, some columns066_009, values066% Adaptive.basis0230, 0, (0,0,1), 69682675114094133854083487, 1924, [(slice066_001_0, true)]⟩
theorem ok066_0046 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0046 = true := by decide +kernel

def job066_0047 : Job table066 :=
  ⟨Adaptive.basis0231, some columns066_009, values066% Adaptive.basis0231, 0, (0,0,1), 76644963263191103157003566, 1925, [(slice066_001_0, true)]⟩
theorem ok066_0047 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0047 = true := by decide +kernel


end Stage7C.Sign
