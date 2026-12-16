import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns065008
import Stage7CClosure.SignColumns065009
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0144 : Job table065 :=
  ⟨radial0094, some columns065_033, values065% radial0094, 0, (0,0,1), 93344166221853172960038813, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0144 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0144 = true := by decide +kernel

def job065_0145 : Job table065 :=
  ⟨Adaptive.basis0549, some columns065_034, values065% Adaptive.basis0549, 0, (0,0,1), 33382953193199280567255166, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0145 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0145 = true := by decide +kernel

def job065_0146 : Job table065 :=
  ⟨Adaptive.basis0550, some columns065_034, values065% Adaptive.basis0550, 0, (0,0,1), 55824402375782885547231440, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0146 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0146 = true := by decide +kernel

def job065_0147 : Job table065 :=
  ⟨Adaptive.basis0455, some columns065_035, values065% Adaptive.basis0455, 0, (0,0,1), 55918904563046932369941162, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0147 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0147 = true := by decide +kernel

def job065_0148 : Job table065 :=
  ⟨Adaptive.basis0456, some columns065_035, values065% Adaptive.basis0456, 0, (0,0,1), 69524480730682123021991123, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0148 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0148 = true := by decide +kernel

def job065_0149 : Job table065 :=
  ⟨radial0071, some columns065_036, values065% radial0071, 0, (0,0,1), 58061583056593402424037590, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0149 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0149 = true := by decide +kernel


end Stage7C.Sign
