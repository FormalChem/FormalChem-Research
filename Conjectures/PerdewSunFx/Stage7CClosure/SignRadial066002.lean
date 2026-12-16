import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0012 : Job table066 :=
  ⟨Adaptive.basis0009, some columns066_000, values066% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice066_001_0, true)]⟩
theorem ok066_0012 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0012 = true := by decide +kernel

def job066_0013 : Job table066 :=
  ⟨radial0059, some columns066_001, values066% radial0059, 0, (0,0,1), 276179493549387868857036121465, 1409, [(slice066_001_0, false)]⟩
theorem ok066_0013 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0013 = true := by decide +kernel

def job066_0014 : Job table066 :=
  ⟨radial0000, some columns066_001, values066% radial0000, 0, (0,0,1), 62694138005566046826714647148, 1435, [(slice066_001_0, false)]⟩
theorem ok066_0014 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0014 = true := by decide +kernel

def job066_0015 : Job table066 :=
  ⟨radial0060, some columns066_001, values066% radial0060, 0, (0,0,1), 179716573509900005621153702153, 1461, [(slice066_001_0, false)]⟩
theorem ok066_0015 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0015 = true := by decide +kernel

def job066_0016 : Job table066 :=
  ⟨Adaptive.basis0010, some columns066_001, values066% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice066_001_0, false)]⟩
theorem ok066_0016 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0016 = true := by decide +kernel

def job066_0017 : Job table066 :=
  ⟨Adaptive.basis0011, some columns066_002, values066% Adaptive.basis0011, 0, (0,0,1), 376133847461650240905674815954, 1761, [(slice066_001_0, true)]⟩
theorem ok066_0017 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0017 = true := by decide +kernel


end Stage7C.Sign
