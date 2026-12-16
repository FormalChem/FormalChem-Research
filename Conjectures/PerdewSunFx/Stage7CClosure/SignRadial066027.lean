import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns066011
import Stage7CClosure.SignColumns066012
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0162 : Job table066 :=
  ⟨radial0038, some columns066_045, values066% radial0038, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice066_001_0, false)]⟩
theorem ok066_0162 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0162 = true := by decide +kernel

def job066_0163 : Job table066 :=
  ⟨Adaptive.basis0553, some columns066_046, values066% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0163 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0163 = true := by decide +kernel

def job066_0164 : Job table066 :=
  ⟨Adaptive.basis0554, some columns066_047, values066% Adaptive.basis0554, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0164 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0164 = true := by decide +kernel

def job066_0165 : Job table066 :=
  ⟨radial0076, some columns066_048, values066% radial0076, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0165 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0165 = true := by decide +kernel

def job066_0166 : Job table066 :=
  ⟨radial0039, some columns066_048, values066% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0166 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0166 = true := by decide +kernel

def job066_0167 : Job table066 :=
  ⟨Adaptive.basis0624, some columns066_049, values066% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0167 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0167 = true := by decide +kernel


end Stage7C.Sign
