import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns066002
import Stage7CClosure.SignColumns066003
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0060 : Job table066 :=
  ⟨radial0088, some columns066_011, values066% radial0088, 0, (0,0,1), 24346755453482500116110491, 1932, [(slice066_001_0, false)]⟩
theorem ok066_0060 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0060 = true := by decide +kernel

def job066_0061 : Job table066 :=
  ⟨radial0089, some columns066_012, values066% radial0089, 0, (0,0,1), 4729509029029867073209307, 1933, [(slice066_001_0, false)]⟩
theorem ok066_0061 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0061 = true := by decide +kernel

def job066_0062 : Job table066 :=
  ⟨Adaptive.basis0379, some columns066_012, values066% Adaptive.basis0379, 0, (0,0,1), 24713702663045902897739266, 1933, [(slice066_001_0, false)]⟩
theorem ok066_0062 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0062 = true := by decide +kernel

def job066_0063 : Job table066 :=
  ⟨radial0090, some columns066_013, values066% radial0090, 0, (0,0,1), 29021067659946208174007065, 1934, [(slice066_001_0, false)]⟩
theorem ok066_0063 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0063 = true := by decide +kernel

def job066_0064 : Job table066 :=
  ⟨radial0091, some columns066_013, values066% radial0091, 0, (0,0,1), 36545534506564307310628095, 1935, [(slice066_001_0, false)]⟩
theorem ok066_0064 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0064 = true := by decide +kernel

def job066_0065 : Job table066 :=
  ⟨radial0092, some columns066_014, values066% radial0092, 0, (0,0,1), 27104273917898720219359255, 1936, [(slice066_001_0, false)]⟩
theorem ok066_0065 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0065 = true := by decide +kernel


end Stage7C.Sign
