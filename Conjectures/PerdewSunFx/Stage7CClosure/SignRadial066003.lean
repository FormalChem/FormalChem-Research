import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0018 : Job table066 :=
  ⟨radial0062, some columns066_002, values066% radial0062, 0, (0,0,1), 883698935346627206924172091305, 1826, [(slice066_001_0, false)]⟩
theorem ok066_0018 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0018 = true := by decide +kernel

def job066_0019 : Job table066 :=
  ⟨radial0063, some columns066_002, values066% radial0063, 0, (0,0,1), 2372815292137077345723420695942, 1836, [(slice066_001_0, false)]⟩
theorem ok066_0019 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0019 = true := by decide +kernel

def job066_0020 : Job table066 :=
  ⟨radial0064, some columns066_002, values066% radial0064, 0, (0,0,1), 4843012729940200914725526969801, 1849, [(slice066_001_0, false)]⟩
theorem ok066_0020 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0020 = true := by decide +kernel

def job066_0021 : Job table066 :=
  ⟨radial0077, some columns066_003, values066% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice066_001_0, true)]⟩
theorem ok066_0021 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0021 = true := by decide +kernel

def job066_0022 : Job table066 :=
  ⟨Adaptive.basis0012, some columns066_003, values066% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice066_001_0, true)]⟩
theorem ok066_0022 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0022 = true := by decide +kernel

def job066_0023 : Job table066 :=
  ⟨Adaptive.basis0496, some columns066_003, values066% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice066_001_0, true)]⟩
theorem ok066_0023 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0023 = true := by decide +kernel


end Stage7C.Sign
