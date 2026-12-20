import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0126 : Job table065 :=
  ⟨Adaptive.basis0082, some columns065_029, values065% Adaptive.basis0082, 0, (0,0,1), 96504883692556393869130096, 1975, [(slice065_000_0, false)]⟩
theorem ok065_0126 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0126 = true := by decide +kernel

def job065_0127 : Job table065 :=
  ⟨radial0041, some columns065_029, values065% radial0041, 0, (0,0,1), 4717852007892928148412876, 1976, [(slice065_000_0, false)]⟩
theorem ok065_0127 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0127 = true := by decide +kernel

def job065_0128 : Job table065 :=
  ⟨Adaptive.basis0085, some columns065_030, values065% Adaptive.basis0085, 0, (0,0,1), 90535399976022162153087958, 1977, [(slice065_000_0, false)]⟩
theorem ok065_0128 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0128 = true := by decide +kernel

def job065_0129 : Job table065 :=
  ⟨Adaptive.basis0086, some columns065_030, values065% Adaptive.basis0086, 0, (0,0,1), 95659837127577388550744787, 1977, [(slice065_000_0, false)]⟩
theorem ok065_0129 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0129 = true := by decide +kernel

def job065_0130 : Job table065 :=
  ⟨Adaptive.basis0087, some columns065_030, values065% Adaptive.basis0087, 0, (0,0,1), 100174660521047175664374731, 1978, [(slice065_000_0, false)]⟩
theorem ok065_0130 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0130 = true := by decide +kernel

def job065_0131 : Job table065 :=
  ⟨Adaptive.basis0088, some columns065_030, values065% Adaptive.basis0088, 0, (0,0,1), 104248990199601881161191914, 1978, [(slice065_000_0, false)]⟩
theorem ok065_0131 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0131 = true := by decide +kernel


end Stage7C.Sign
