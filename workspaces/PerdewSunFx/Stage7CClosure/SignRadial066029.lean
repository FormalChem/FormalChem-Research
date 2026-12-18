import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0174 : Job table066 :=
  ⟨radial0102, some columns066_000, values066% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0174 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0174 = true := by decide +kernel

def job066_0175 : Job table066 :=
  ⟨Adaptive.basis0128, some columns066_000, values066% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice066_001_0, false)]⟩
theorem ok066_0175 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0175 = true := by decide +kernel

def job066_0176 : Job table066 :=
  ⟨Adaptive.basis0129, some columns066_000, values066% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice066_001_0, false)]⟩
theorem ok066_0176 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0176 = true := by decide +kernel

def job066_0177 : Job table066 :=
  ⟨Adaptive.basis0344, some columns066_000, values066% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice066_001_0, false)]⟩
theorem ok066_0177 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0177 = true := by decide +kernel

def job066_0178 : Job table066 :=
  ⟨Adaptive.basis0221, some columns066_000, values066% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice066_001_0, false)]⟩
theorem ok066_0178 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0178 = true := by decide +kernel

def job066_0179 : Job table066 :=
  ⟨Adaptive.basis0345, some columns066_000, values066% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice066_001_0, false)]⟩
theorem ok066_0179 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0179 = true := by decide +kernel


end Stage7C.Sign
