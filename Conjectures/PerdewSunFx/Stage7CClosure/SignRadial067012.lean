import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns067003
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0072 : Job table067 :=
  ⟨radial0116, some columns067_014, values067% radial0116, 0, (0,0,1), 25739206877276729540239894, 1937, [(slice067_001_0, false)]⟩
theorem ok067_0072 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0072 = true := by decide +kernel

def job067_0073 : Job table067 :=
  ⟨radial0117, some columns067_014, values067% radial0117, 0, (0,0,1), 34645008235720406794204687, 1938, [(slice067_001_0, false)]⟩
theorem ok067_0073 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0073 = true := by decide +kernel

def job067_0074 : Job table067 :=
  ⟨Adaptive.basis0250, some columns067_014, values067% Adaptive.basis0250, 0, (0,0,1), 12705972151286506131214686, 1939, [(slice067_001_0, false)]⟩
theorem ok067_0074 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0074 = true := by decide +kernel

def job067_0075 : Job table067 :=
  ⟨Adaptive.basis0251, some columns067_014, values067% Adaptive.basis0251, 0, (0,0,1), 29287279912249279114601717, 1939, [(slice067_001_0, false)]⟩
theorem ok067_0075 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0075 = true := by decide +kernel

def job067_0076 : Job table067 :=
  ⟨Adaptive.basis0252, some columns067_015, values067% Adaptive.basis0252, 0, (0,0,1), 45202795230191878019998384, 1940, [(slice067_001_0, false)]⟩
theorem ok067_0076 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0076 = true := by decide +kernel

def job067_0077 : Job table067 :=
  ⟨Adaptive.basis0253, some columns067_015, values067% Adaptive.basis0253, 0, (0,0,1), 63215359999943062398926179, 1941, [(slice067_001_0, false)]⟩
theorem ok067_0077 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0077 = true := by decide +kernel


end Stage7C.Sign
