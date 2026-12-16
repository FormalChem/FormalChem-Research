import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0186 : Job table065 :=
  ⟨Adaptive.basis0133, some columns065_000, values065% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice065_000_0, false)]⟩
theorem ok065_0186 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0186 = true := by decide +kernel

def job065_0187 : Job table065 :=
  ⟨Adaptive.basis0346, some columns065_000, values065% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice065_000_0, false)]⟩
theorem ok065_0187 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0187 = true := by decide +kernel

def job065_0188 : Job table065 :=
  ⟨Adaptive.basis0134, some columns065_000, values065% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice065_000_0, false)]⟩
theorem ok065_0188 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0188 = true := by decide +kernel

def job065_0189 : Job table065 :=
  ⟨Adaptive.basis0135, some columns065_000, values065% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice065_000_0, false)]⟩
theorem ok065_0189 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0189 = true := by decide +kernel

def job065_0190 : Job table065 :=
  ⟨Adaptive.basis0492, some columns065_000, values065% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice065_000_0, false)]⟩
theorem ok065_0190 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0190 = true := by decide +kernel

def job065_0191 : Job table065 :=
  ⟨Adaptive.basis0136, some columns065_000, values065% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice065_000_0, false)]⟩
theorem ok065_0191 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0191 = true := by decide +kernel


end Stage7C.Sign
