import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns065012
import Stage7CClosure.SignColumns065013
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0168 : Job table065 :=
  ⟨radial0039, some columns065_049, values065% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0168 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0168 = true := by decide +kernel

def job065_0169 : Job table065 :=
  ⟨Adaptive.basis0624, some columns065_050, values065% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0169 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0169 = true := by decide +kernel

def job065_0170 : Job table065 :=
  ⟨Adaptive.basis0625, some columns065_051, values065% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0170 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0170 = true := by decide +kernel

def job065_0171 : Job table065 :=
  ⟨Adaptive.basis0121, some columns065_052, values065% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0171 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0171 = true := by decide +kernel

def job065_0172 : Job table065 :=
  ⟨Adaptive.basis0486, some columns065_053, values065% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0172 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0172 = true := by decide +kernel

def job065_0173 : Job table065 :=
  ⟨Adaptive.basis0559, some columns065_054, values065% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice065_000_0, false)]⟩
theorem ok065_0173 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0173 = true := by decide +kernel


end Stage7C.Sign
