import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0192 : Job table065 :=
  ⟨Adaptive.basis0137, some columns065_000, values065% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice065_000_0, false)]⟩
theorem ok065_0192 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0192 = true := by decide +kernel

def job065_0193 : Job table065 :=
  ⟨Adaptive.basis0138, some columns065_000, values065% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice065_000_0, false)]⟩
theorem ok065_0193 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0193 = true := by decide +kernel

def job065_0194 : Job table065 :=
  ⟨Adaptive.basis0347, some columns065_000, values065% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice065_000_0, false)]⟩
theorem ok065_0194 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0194 = true := by decide +kernel

def job065_0195 : Job table065 :=
  ⟨Adaptive.basis0139, some columns065_000, values065% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice065_000_0, false)]⟩
theorem ok065_0195 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0195 = true := by decide +kernel

def job065_0196 : Job table065 :=
  ⟨Adaptive.basis0026, some columns065_000, values065% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice065_000_0, false)]⟩
theorem ok065_0196 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0196 = true := by decide +kernel

def part065_0197 : Part table065 := (139810112, 0, (0,0,1), .inr [(slice065_000_0, false)])
theorem ok065_0197 : check table065 118681252145167521256325844196917248 144642736437841659398978325843017728 134217728 0 part065_0197 = true := by decide +kernel


end Stage7C.Sign
