import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns065000
import Stage7CClosure.SignWindows065000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job065_0018 : Job table065 :=
  ⟨Adaptive.basis0011, some columns065_002, values065% Adaptive.basis0011, 0, (0,0,1), 439698459303874066994743707314, 1761, [(slice065_000_0, true)]⟩
theorem ok065_0018 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0018 = true := by decide +kernel

def job065_0019 : Job table065 :=
  ⟨radial0062, some columns065_002, values065% radial0062, 0, (0,0,1), 883698935346627206924172091305, 1826, [(slice065_000_0, true)]⟩
theorem ok065_0019 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0019 = true := by decide +kernel

def job065_0020 : Job table065 :=
  ⟨radial0063, some columns065_002, values065% radial0063, 0, (0,0,1), 2372815292137077345723420695942, 1836, [(slice065_000_0, true)]⟩
theorem ok065_0020 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0020 = true := by decide +kernel

def job065_0021 : Job table065 :=
  ⟨radial0064, some columns065_002, values065% radial0064, 0, (0,0,1), 4843012729940200914725526969801, 1849, [(slice065_000_0, true)]⟩
theorem ok065_0021 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0021 = true := by decide +kernel

def job065_0022 : Job table065 :=
  ⟨radial0077, some columns065_003, values065% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice065_000_0, false)]⟩
theorem ok065_0022 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0022 = true := by decide +kernel

def job065_0023 : Job table065 :=
  ⟨Adaptive.basis0012, some columns065_003, values065% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice065_000_0, false)]⟩
theorem ok065_0023 : run table065 118681252145167521256325844196917248 144642736437841659398978325843017728 0 job065_0023 = true := by decide +kernel


end Stage7C.Sign
