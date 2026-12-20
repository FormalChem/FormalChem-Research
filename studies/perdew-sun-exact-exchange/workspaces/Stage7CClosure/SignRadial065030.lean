import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0180 : Job table065 :=
  ⟨Adaptive.basis0344, some columns065_000, values065% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice065_000_0, false)]⟩
theorem ok065_0180 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0180 = true := by decide +kernel

def job065_0181 : Job table065 :=
  ⟨Adaptive.basis0221, some columns065_000, values065% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice065_000_0, false)]⟩
theorem ok065_0181 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0181 = true := by decide +kernel

def job065_0182 : Job table065 :=
  ⟨Adaptive.basis0345, some columns065_000, values065% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice065_000_0, false)]⟩
theorem ok065_0182 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0182 = true := by decide +kernel

def job065_0183 : Job table065 :=
  ⟨Adaptive.basis0491, some columns065_000, values065% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice065_000_0, false)]⟩
theorem ok065_0183 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0183 = true := by decide +kernel

def job065_0184 : Job table065 :=
  ⟨Adaptive.basis0222, some columns065_000, values065% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice065_000_0, false)]⟩
theorem ok065_0184 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0184 = true := by decide +kernel

def job065_0185 : Job table065 :=
  ⟨Adaptive.basis0132, some columns065_000, values065% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice065_000_0, false)]⟩
theorem ok065_0185 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0185 = true := by decide +kernel


end Stage7C.Sign
