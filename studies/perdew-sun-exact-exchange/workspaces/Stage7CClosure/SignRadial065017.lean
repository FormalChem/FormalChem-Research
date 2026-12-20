import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.SignColumns065006
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0102 : Job table065 :=
  ⟨Adaptive.basis0164, some columns065_026, values065% Adaptive.basis0164, 0, (0,0,1), 57291998206557100526344482, 1962, [(slice065_000_0, false)]⟩
theorem ok065_0102 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0102 = true := by decide +kernel

def job065_0103 : Job table065 :=
  ⟨Adaptive.basis0165, some columns065_026, values065% Adaptive.basis0165, 0, (0,0,1), 59121540088516223678128395, 1963, [(slice065_000_0, false)]⟩
theorem ok065_0103 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0103 = true := by decide +kernel

def job065_0104 : Job table065 :=
  ⟨Adaptive.basis0166, some columns065_026, values065% Adaptive.basis0166, 0, (0,0,1), 60410554928917604695216023, 1963, [(slice065_000_0, false)]⟩
theorem ok065_0104 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0104 = true := by decide +kernel

def job065_0105 : Job table065 :=
  ⟨Adaptive.basis0167, some columns065_026, values065% Adaptive.basis0167, 0, (0,0,1), 61415976841682588375407331, 1964, [(slice065_000_0, false)]⟩
theorem ok065_0105 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0105 = true := by decide +kernel

def job065_0106 : Job table065 :=
  ⟨Adaptive.basis0168, some columns065_026, values065% Adaptive.basis0168, 0, (0,0,1), 62190728071288206243222023, 1965, [(slice065_000_0, false)]⟩
theorem ok065_0106 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0106 = true := by decide +kernel

def job065_0107 : Job table065 :=
  ⟨Adaptive.basis0169, some columns065_027, values065% Adaptive.basis0169, 0, (0,0,1), 33230492573726977777958965, 1965, [(slice065_000_0, false)]⟩
theorem ok065_0107 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0107 = true := by decide +kernel


end Stage7C.Sign
