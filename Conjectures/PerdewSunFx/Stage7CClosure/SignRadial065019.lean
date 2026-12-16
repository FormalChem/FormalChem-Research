import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.SignColumns065007
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0114 : Job table065 :=
  ⟨Adaptive.basis0070, some columns065_028, values065% Adaptive.basis0070, 0, (0,0,1), 88627131332200333954224977, 1969, [(slice065_000_0, false)]⟩
theorem ok065_0114 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0114 = true := by decide +kernel

def job065_0115 : Job table065 :=
  ⟨Adaptive.basis0071, some columns065_028, values065% Adaptive.basis0071, 0, (0,0,1), 89610495597204249277162800, 1970, [(slice065_000_0, false)]⟩
theorem ok065_0115 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0115 = true := by decide +kernel

def job065_0116 : Job table065 :=
  ⟨Adaptive.basis0072, some columns065_028, values065% Adaptive.basis0072, 0, (0,0,1), 90531865432662995135545415, 1970, [(slice065_000_0, false)]⟩
theorem ok065_0116 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0116 = true := by decide +kernel

def job065_0117 : Job table065 :=
  ⟨Adaptive.basis0073, some columns065_028, values065% Adaptive.basis0073, 0, (0,0,1), 91394394212382108330556468, 1971, [(slice065_000_0, false)]⟩
theorem ok065_0117 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0117 = true := by decide +kernel

def job065_0118 : Job table065 :=
  ⟨Adaptive.basis0074, some columns065_028, values065% Adaptive.basis0074, 0, (0,0,1), 92064552826443837456851964, 1971, [(slice065_000_0, false)]⟩
theorem ok065_0118 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0118 = true := by decide +kernel

def job065_0119 : Job table065 :=
  ⟨Adaptive.basis0075, some columns065_029, values065% Adaptive.basis0075, 0, (0,0,1), 75249036626042859191390657, 1972, [(slice065_000_0, false)]⟩
theorem ok065_0119 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0119 = true := by decide +kernel


end Stage7C.Sign
