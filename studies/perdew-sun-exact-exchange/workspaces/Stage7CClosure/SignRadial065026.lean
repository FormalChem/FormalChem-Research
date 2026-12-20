import Stage7CClosure.SignBasis007
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignColumns065010
import Stage7CClosure.SignColumns065011
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0156 : Job table065 :=
  ⟨radial0046, some columns065_041, values065% radial0046, 0, (0,0,1), 2428950442073434819740968, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0156 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0156 = true := by decide +kernel

def job065_0157 : Job table065 :=
  ⟨radial0047, some columns065_042, values065% radial0047, 0, (0,0,1), 6251084304387306961568122, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0157 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0157 = true := by decide +kernel

def job065_0158 : Job table065 :=
  ⟨radial0096, some columns065_043, values065% radial0096, 0, (0,0,1), 23473506725064740155536057, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0158 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0158 = true := by decide +kernel

def job065_0159 : Job table065 :=
  ⟨radial0097, some columns065_044, values065% radial0097, 0, (0,0,1), 27394244211618908435628695, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0159 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0159 = true := by decide +kernel

def job065_0160 : Job table065 :=
  ⟨radial0098, some columns065_044, values065% radial0098, 0, (0,0,1), 28714009743597622421003677, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0160 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0160 = true := by decide +kernel

def job065_0161 : Job table065 :=
  ⟨radial0099, some columns065_045, values065% radial0099, 0, (0,0,1), 6672987268141726301949692, 1988, [(slice065_000_0, false)]⟩
theorem ok065_0161 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0161 = true := by decide +kernel


end Stage7C.Sign
