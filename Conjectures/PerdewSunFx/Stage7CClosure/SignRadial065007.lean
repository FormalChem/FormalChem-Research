import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignColumns065002
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0042 : Job table065 :=
  ⟨radial0069, some columns065_008, values065% radial0069, 0, (0,0,1), 78214561083110497607521712, 1922, [(slice065_000_0, false)]⟩
theorem ok065_0042 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0042 = true := by decide +kernel

def job065_0043 : Job table065 :=
  ⟨radial0070, some columns065_008, values065% radial0070, 0, (0,0,1), 80593049217655290887329103, 1923, [(slice065_000_0, false)]⟩
theorem ok065_0043 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0043 = true := by decide +kernel

def job065_0044 : Job table065 :=
  ⟨Adaptive.basis0228, some columns065_009, values065% Adaptive.basis0228, 0, (0,0,1), 62869924753810234487648210, 1923, [(slice065_000_0, false)]⟩
theorem ok065_0044 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0044 = true := by decide +kernel

def job065_0045 : Job table065 :=
  ⟨Adaptive.basis0229, some columns065_009, values065% Adaptive.basis0229, 0, (0,0,1), 70375368992256285603228764, 1924, [(slice065_000_0, false)]⟩
theorem ok065_0045 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0045 = true := by decide +kernel

def job065_0046 : Job table065 :=
  ⟨Adaptive.basis0230, some columns065_009, values065% Adaptive.basis0230, 0, (0,0,1), 76855278261687415061992223, 1924, [(slice065_000_0, false)]⟩
theorem ok065_0046 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0046 = true := by decide +kernel

def job065_0047 : Job table065 :=
  ⟨Adaptive.basis0231, some columns065_009, values065% Adaptive.basis0231, 0, (0,0,1), 82506895338484025988439016, 1925, [(slice065_000_0, true)]⟩
theorem ok065_0047 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0047 = true := by decide +kernel


end Stage7C.Sign
