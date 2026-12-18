import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns065006
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0108 : Job table065 :=
  ⟨Adaptive.basis0170, some columns065_027, values065% Adaptive.basis0170, 0, (0,0,1), 44770132156536563138276018, 1966, [(slice065_000_0, false)]⟩
theorem ok065_0108 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0108 = true := by decide +kernel

def job065_0109 : Job table065 :=
  ⟨Adaptive.basis0171, some columns065_027, values065% Adaptive.basis0171, 0, (0,0,1), 47653351743029612341740797, 1966, [(slice065_000_0, false)]⟩
theorem ok065_0109 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0109 = true := by decide +kernel

def job065_0110 : Job table065 :=
  ⟨Adaptive.basis0172, some columns065_027, values065% Adaptive.basis0172, 0, (0,0,1), 53579421050101928424547513, 1967, [(slice065_000_0, false)]⟩
theorem ok065_0110 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0110 = true := by decide +kernel

def job065_0111 : Job table065 :=
  ⟨Adaptive.basis0276, some columns065_027, values065% Adaptive.basis0276, 0, (0,0,1), 58736857071311136677831660, 1967, [(slice065_000_0, false)]⟩
theorem ok065_0111 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0111 = true := by decide +kernel

def job065_0112 : Job table065 :=
  ⟨Adaptive.basis0277, some columns065_027, values065% Adaptive.basis0277, 0, (0,0,1), 62793354849027853780017992, 1968, [(slice065_000_0, false)]⟩
theorem ok065_0112 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0112 = true := by decide +kernel

def job065_0113 : Job table065 :=
  ⟨Adaptive.basis0069, some columns065_028, values065% Adaptive.basis0069, 0, (0,0,1), 87573661176703278573528706, 1969, [(slice065_000_0, false)]⟩
theorem ok065_0113 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0113 = true := by decide +kernel


end Stage7C.Sign
