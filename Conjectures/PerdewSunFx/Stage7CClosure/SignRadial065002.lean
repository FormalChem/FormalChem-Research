import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0012 : Job table065 :=
  ⟨Adaptive.basis0009, some columns065_000, values065% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice065_000_0, true)]⟩
theorem ok065_0012 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0012 = true := by decide +kernel

def job065_0013 : Job table065 :=
  ⟨radial0059, some columns065_001, values065% radial0059, 0, (0,0,1), 276179493549387868857036121465, 1409, [(slice065_000_0, false)]⟩
theorem ok065_0013 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0013 = true := by decide +kernel

def job065_0014 : Job table065 :=
  ⟨radial0000, some columns065_001, values065% radial0000, 0, (0,0,1), 66964616011808439320878505445, 1435, [(slice065_000_0, false)]⟩
theorem ok065_0014 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0014 = true := by decide +kernel

def job065_0015 : Job table065 :=
  ⟨radial0060, some columns065_001, values065% radial0060, 0, (0,0,1), 180165682513455904741033351690, 1461, [(slice065_000_0, false)]⟩
theorem ok065_0015 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0015 = true := by decide +kernel

def job065_0016 : Job table065 :=
  ⟨radial0061, some columns065_001, values065% radial0061, 0, (0,0,1), 210792097765210248038064946632, 1477, [(slice065_000_0, false)]⟩
theorem ok065_0016 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0016 = true := by decide +kernel

def job065_0017 : Job table065 :=
  ⟨Adaptive.basis0010, some columns065_001, values065% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice065_000_0, false)]⟩
theorem ok065_0017 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0017 = true := by decide +kernel


end Stage7C.Sign
