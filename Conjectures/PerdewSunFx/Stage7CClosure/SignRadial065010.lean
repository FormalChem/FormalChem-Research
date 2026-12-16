import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignColumns065002
import Stage7CClosure.SignColumns065003
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0060 : Job table065 :=
  ⟨radial0088, some columns065_011, values065% radial0088, 0, (0,0,1), 24450187806853490634684047, 1932, [(slice065_000_0, false)]⟩
theorem ok065_0060 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0060 = true := by decide +kernel

def job065_0061 : Job table065 :=
  ⟨radial0089, some columns065_012, values065% radial0089, 0, (0,0,1), 8601394334424915912640723, 1933, [(slice065_000_0, false)]⟩
theorem ok065_0061 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0061 = true := by decide +kernel

def job065_0062 : Job table065 :=
  ⟨Adaptive.basis0379, some columns065_012, values065% Adaptive.basis0379, 0, (0,0,1), 25609190684455535984832957, 1933, [(slice065_000_0, false)]⟩
theorem ok065_0062 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0062 = true := by decide +kernel

def job065_0063 : Job table065 :=
  ⟨radial0090, some columns065_013, values065% radial0090, 0, (0,0,1), 24586875219191208678165544, 1934, [(slice065_000_0, false)]⟩
theorem ok065_0063 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0063 = true := by decide +kernel

def job065_0064 : Job table065 :=
  ⟨radial0091, some columns065_013, values065% radial0091, 0, (0,0,1), 32260508785218711293751365, 1935, [(slice065_000_0, false)]⟩
theorem ok065_0064 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0064 = true := by decide +kernel

def job065_0065 : Job table065 :=
  ⟨radial0092, some columns065_014, values065% radial0092, 0, (0,0,1), 25785030839427625134699541, 1936, [(slice065_000_0, false)]⟩
theorem ok065_0065 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0065 = true := by decide +kernel


end Stage7C.Sign
