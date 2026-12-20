import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0018 : Job table067 :=
  ⟨Adaptive.basis0011, some columns067_002, values067% Adaptive.basis0011, 0, (0,0,1), 191213559446997106493071024002, 1761, [(slice067_001_0, false)]⟩
theorem ok067_0018 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0018 = true := by decide +kernel

def job067_0019 : Job table067 :=
  ⟨radial0062, some columns067_002, values067% radial0062, 0, (0,0,1), 883698935346627206924172091305, 1826, [(slice067_001_0, false)]⟩
theorem ok067_0019 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0019 = true := by decide +kernel

def job067_0020 : Job table067 :=
  ⟨radial0063, some columns067_002, values067% radial0063, 0, (0,0,1), 2372815292137077345723420695942, 1836, [(slice067_001_0, false)]⟩
theorem ok067_0020 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0020 = true := by decide +kernel

def job067_0021 : Job table067 :=
  ⟨radial0064, some columns067_002, values067% radial0064, 0, (0,0,1), 4843012729940200914725526969801, 1849, [(slice067_001_0, false)]⟩
theorem ok067_0021 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0021 = true := by decide +kernel

def job067_0022 : Job table067 :=
  ⟨radial0077, some columns067_003, values067% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice067_001_0, true)]⟩
theorem ok067_0022 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0022 = true := by decide +kernel

def job067_0023 : Job table067 :=
  ⟨Adaptive.basis0012, some columns067_003, values067% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice067_001_0, true)]⟩
theorem ok067_0023 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0023 = true := by decide +kernel


end Stage7C.Sign
