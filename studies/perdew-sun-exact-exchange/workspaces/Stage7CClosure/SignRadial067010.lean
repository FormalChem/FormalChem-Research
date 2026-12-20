import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns067002
import Stage7CClosure.SignWindows067000
import Stage7CClosure.SignWindows067002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0060 : Job table067 :=
  ⟨Adaptive.basis0369, some columns067_011, values067% Adaptive.basis0369, 0, (0,0,1), 49743393316661981113645910, 1929, [(slice067_000_1, false), (slice067_002_0, false)]⟩
theorem ok067_0060 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0060 = true := by decide +kernel

def job067_0061 : Job table067 :=
  ⟨Adaptive.basis0370, some columns067_011, values067% Adaptive.basis0370, 0, (0,0,1), 50880557335007196714823603, 1929, [(slice067_000_1, false), (slice067_002_0, false)]⟩
theorem ok067_0061 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0061 = true := by decide +kernel

def job067_0062 : Job table067 :=
  ⟨Adaptive.basis0371, some columns067_011, values067% Adaptive.basis0371, 0, (0,0,1), 52645618357811487933695813, 1930, [(slice067_000_1, false), (slice067_002_1, false)]⟩
theorem ok067_0062 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0062 = true := by decide +kernel

def job067_0063 : Job table067 :=
  ⟨Adaptive.basis0372, some columns067_011, values067% Adaptive.basis0372, 0, (0,0,1), 52185473189478104375363782, 1930, [(slice067_000_1, false), (slice067_002_1, false)]⟩
theorem ok067_0063 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0063 = true := by decide +kernel

def job067_0064 : Job table067 :=
  ⟨radial0087, some columns067_011, values067% radial0087, 0, (0,0,1), 12085248358865454033903649, 1931, [(slice067_000_1, false), (slice067_002_1, false)]⟩
theorem ok067_0064 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0064 = true := by decide +kernel

def job067_0065 : Job table067 :=
  ⟨radial0088, some columns067_011, values067% radial0088, 0, (0,0,1), 19563753151411638200298761, 1932, [(slice067_000_1, false), (slice067_002_1, false)]⟩
theorem ok067_0065 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0065 = true := by decide +kernel


end Stage7C.Sign
