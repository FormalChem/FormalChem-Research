import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.SignColumns065006
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0096 : Job table065 :=
  ⟨Adaptive.basis0158, some columns065_024, values065% Adaptive.basis0158, 0, (0,0,1), 49786534979225977354245435, 1959, [(slice065_000_0, false)]⟩
theorem ok065_0096 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0096 = true := by decide +kernel

def job065_0097 : Job table065 :=
  ⟨Adaptive.basis0159, some columns065_024, values065% Adaptive.basis0159, 0, (0,0,1), 55619671583876246935859738, 1959, [(slice065_000_0, false)]⟩
theorem ok065_0097 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0097 = true := by decide +kernel

def job065_0098 : Job table065 :=
  ⟨Adaptive.basis0160, some columns065_024, values065% Adaptive.basis0160, 0, (0,0,1), 60788925523393533269685084, 1960, [(slice065_000_0, false)]⟩
theorem ok065_0098 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0098 = true := by decide +kernel

def job065_0099 : Job table065 :=
  ⟨Adaptive.basis0161, some columns065_025, values065% Adaptive.basis0161, 0, (0,0,1), 65079993080273619547461623, 1960, [(slice065_000_0, false)]⟩
theorem ok065_0099 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0099 = true := by decide +kernel

def job065_0100 : Job table065 :=
  ⟨Adaptive.basis0162, some columns065_025, values065% Adaptive.basis0162, 0, (0,0,1), 68505859649697721302094053, 1961, [(slice065_000_0, false)]⟩
theorem ok065_0100 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0100 = true := by decide +kernel

def job065_0101 : Job table065 :=
  ⟨Adaptive.basis0163, some columns065_025, values065% Adaptive.basis0163, 0, (0,0,1), 68346537278124342345664008, 1962, [(slice065_000_0, false)]⟩
theorem ok065_0101 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0101 = true := by decide +kernel


end Stage7C.Sign
