import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns065002
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0054 : Job table065 :=
  ⟨Adaptive.basis0507, some columns065_011, values065% Adaptive.basis0507, 0, (0,0,1), 92125967562849760542667037, 1928, [(slice065_000_0, false)]⟩
theorem ok065_0054 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0054 = true := by decide +kernel

def job065_0055 : Job table065 :=
  ⟨Adaptive.basis0508, some columns065_011, values065% Adaptive.basis0508, 0, (0,0,1), 92487856110812055159140950, 1929, [(slice065_000_0, false)]⟩
theorem ok065_0055 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0055 = true := by decide +kernel

def job065_0056 : Job table065 :=
  ⟨Adaptive.basis0369, some columns065_011, values065% Adaptive.basis0369, 0, (0,0,1), 92247102455114801851944948, 1929, [(slice065_000_0, false)]⟩
theorem ok065_0056 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0056 = true := by decide +kernel

def job065_0057 : Job table065 :=
  ⟨Adaptive.basis0370, some columns065_011, values065% Adaptive.basis0370, 0, (0,0,1), 91733708068753394541050885, 1929, [(slice065_000_0, false)]⟩
theorem ok065_0057 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0057 = true := by decide +kernel

def job065_0058 : Job table065 :=
  ⟨radial0086, some columns065_011, values065% radial0086, 0, (0,0,1), 6520755648585693811882347, 1930, [(slice065_000_0, false)]⟩
theorem ok065_0058 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0058 = true := by decide +kernel

def job065_0059 : Job table065 :=
  ⟨radial0087, some columns065_011, values065% radial0087, 0, (0,0,1), 18895365268160988861228502, 1931, [(slice065_000_0, false)]⟩
theorem ok065_0059 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0059 = true := by decide +kernel


end Stage7C.Sign
