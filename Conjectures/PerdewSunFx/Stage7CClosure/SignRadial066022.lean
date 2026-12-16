import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns066007
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0132 : Job table066 :=
  ⟨Adaptive.basis0089, some columns066_030, values066% Adaptive.basis0089, 0, (0,0,1), 26116338219233184952182125, 1979, [(slice066_001_0, false)]⟩
theorem ok066_0132 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0132 = true := by decide +kernel

def job066_0133 : Job table066 :=
  ⟨Adaptive.basis0090, some columns066_030, values066% Adaptive.basis0090, 0, (0,0,1), 44331623916361101249775743, 1980, [(slice066_001_0, false)]⟩
theorem ok066_0133 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0133 = true := by decide +kernel

def job066_0134 : Job table066 :=
  ⟨Adaptive.basis0091, some columns066_030, values066% Adaptive.basis0091, 0, (0,0,1), 50991692098618404183513920, 1981, [(slice066_001_0, false)]⟩
theorem ok066_0134 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0134 = true := by decide +kernel

def job066_0135 : Job table066 :=
  ⟨radial0044, some columns066_031, values066% radial0044, 0, (0,0,1), 31847939566360862984784565, 1982, [(slice066_001_0, false)]⟩
theorem ok066_0135 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0135 = true := by decide +kernel

def job066_0136 : Job table066 :=
  ⟨radial0045, some columns066_031, values066% radial0045, 0, (0,0,1), 52226160517719500863666292, 1983, [(slice066_001_0, false)]⟩
theorem ok066_0136 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0136 = true := by decide +kernel

def job066_0137 : Job table066 :=
  ⟨Adaptive.basis0608, some columns066_031, values066% Adaptive.basis0608, 0, (0,0,1), 67427018389038610327528304, 1984, [(slice066_001_0, false)]⟩
theorem ok066_0137 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0137 = true := by decide +kernel


end Stage7C.Sign
