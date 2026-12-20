import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignColumns065001
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0024 : Job table065 :=
  ⟨Adaptive.basis0496, some columns065_003, values065% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice065_000_0, true)]⟩
theorem ok065_0024 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0024 = true := by decide +kernel

def job065_0025 : Job table065 :=
  ⟨radial0021, some columns065_003, values065% radial0021, 0, (0,0,1), 7962933292420287701645931276, 1889, [(slice065_000_0, true)]⟩
theorem ok065_0025 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0025 = true := by decide +kernel

def job065_0026 : Job table065 :=
  ⟨radial0022, some columns065_003, values065% radial0022, 0, (0,0,1), 1964577081793100142406194333, 1892, [(slice065_000_0, true)]⟩
theorem ok065_0026 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0026 = true := by decide +kernel

def job065_0027 : Job table065 :=
  ⟨Adaptive.basis0583, some columns065_004, values065% Adaptive.basis0583, 0, (0,0,1), 2745885709668781825214642854, 1895, [(slice065_000_0, true)]⟩
theorem ok065_0027 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0027 = true := by decide +kernel

def job065_0028 : Job table065 :=
  ⟨Adaptive.basis0584, some columns065_004, values065% Adaptive.basis0584, 0, (0,0,1), 3104205028868021850693332763, 1898, [(slice065_000_0, true)]⟩
theorem ok065_0028 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0028 = true := by decide +kernel

def job065_0029 : Job table065 :=
  ⟨radial0078, some columns065_004, values065% radial0078, 0, (0,0,1), 2875087267672614601560319813, 1900, [(slice065_000_0, true)]⟩
theorem ok065_0029 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0029 = true := by decide +kernel


end Stage7C.Sign
