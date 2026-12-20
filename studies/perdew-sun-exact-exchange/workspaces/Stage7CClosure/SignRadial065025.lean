import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns065009
import Stage7CClosure.SignColumns065010
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0150 : Job table065 :=
  ⟨radial0072, some columns065_036, values065% radial0072, 0, (0,0,1), 64611912430324265777325501, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0150 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0150 = true := by decide +kernel

def job065_0151 : Job table065 :=
  ⟨radial0073, some columns065_037, values065% radial0073, 0, (0,0,1), 42061410481901662046120473, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0151 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0151 = true := by decide +kernel

def job065_0152 : Job table065 :=
  ⟨radial0074, some columns065_038, values065% radial0074, 0, (0,0,1), 61239085183078102723208306, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0152 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0152 = true := by decide +kernel

def job065_0153 : Job table065 :=
  ⟨Adaptive.basis0616, some columns065_039, values065% Adaptive.basis0616, 0, (0,0,1), 48495061799333125266254226, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0153 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0153 = true := by decide +kernel

def job065_0154 : Job table065 :=
  ⟨Adaptive.basis0617, some columns065_039, values065% Adaptive.basis0617, 0, (0,0,1), 54430021543012910860877220, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0154 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0154 = true := by decide +kernel

def job065_0155 : Job table065 :=
  ⟨radial0095, some columns065_040, values065% radial0095, 0, (0,0,1), 16906070119746803215974113, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0155 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0155 = true := by decide +kernel


end Stage7C.Sign
