import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0132 : Job table065 :=
  ⟨Adaptive.basis0089, some columns065_030, values065% Adaptive.basis0089, 0, (0,0,1), 26207998162966612563538518, 1979, [(slice065_000_0, false)]⟩
theorem ok065_0132 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0132 = true := by decide +kernel

def job065_0133 : Job table065 :=
  ⟨Adaptive.basis0090, some columns065_030, values065% Adaptive.basis0090, 0, (0,0,1), 43302902758973557955223158, 1980, [(slice065_000_0, false)]⟩
theorem ok065_0133 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0133 = true := by decide +kernel

def job065_0134 : Job table065 :=
  ⟨Adaptive.basis0091, some columns065_030, values065% Adaptive.basis0091, 0, (0,0,1), 49548147867563634567671592, 1981, [(slice065_000_0, false)]⟩
theorem ok065_0134 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0134 = true := by decide +kernel

def job065_0135 : Job table065 :=
  ⟨radial0044, some columns065_031, values065% radial0044, 0, (0,0,1), 33651349026030877918150717, 1982, [(slice065_000_0, false)]⟩
theorem ok065_0135 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0135 = true := by decide +kernel

def job065_0136 : Job table065 :=
  ⟨radial0045, some columns065_031, values065% radial0045, 0, (0,0,1), 52644386971971522434267173, 1983, [(slice065_000_0, false)]⟩
theorem ok065_0136 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0136 = true := by decide +kernel

def job065_0137 : Job table065 :=
  ⟨Adaptive.basis0608, some columns065_031, values065% Adaptive.basis0608, 0, (0,0,1), 66655196107116508399716863, 1984, [(slice065_000_0, false)]⟩
theorem ok065_0137 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0137 = true := by decide +kernel


end Stage7C.Sign
