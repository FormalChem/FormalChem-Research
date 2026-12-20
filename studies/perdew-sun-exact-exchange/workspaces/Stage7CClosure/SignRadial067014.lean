import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignColumns067004
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0084 : Job table067 :=
  ⟨Adaptive.basis0260, some columns067_017, values067% Adaptive.basis0260, 0, (0,0,1), 37700246709121147795609194, 1946, [(slice067_001_0, false)]⟩
theorem ok067_0084 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0084 = true := by decide +kernel

def job067_0085 : Job table067 :=
  ⟨Adaptive.basis0261, some columns067_017, values067% Adaptive.basis0261, 0, (0,0,1), 44078665107979848115838276, 1947, [(slice067_001_0, false)]⟩
theorem ok067_0085 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0085 = true := by decide +kernel

def job067_0086 : Job table067 :=
  ⟨Adaptive.basis0262, some columns067_018, values067% Adaptive.basis0262, 0, (0,0,1), 35437817021952611422548506, 1948, [(slice067_001_0, false)]⟩
theorem ok067_0086 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0086 = true := by decide +kernel

def job067_0087 : Job table067 :=
  ⟨Adaptive.basis0263, some columns067_018, values067% Adaptive.basis0263, 0, (0,0,1), 44465100541256602443974993, 1948, [(slice067_001_0, false)]⟩
theorem ok067_0087 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0087 = true := by decide +kernel

def job067_0088 : Job table067 :=
  ⟨Adaptive.basis0264, some columns067_019, values067% Adaptive.basis0264, 0, (0,0,1), 51217417932766012571274528, 1949, [(slice067_001_0, false)]⟩
theorem ok067_0088 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0088 = true := by decide +kernel

def job067_0089 : Job table067 :=
  ⟨Adaptive.basis0265, some columns067_019, values067% Adaptive.basis0265, 0, (0,0,1), 63081152389189166116322993, 1950, [(slice067_001_0, false)]⟩
theorem ok067_0089 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0089 = true := by decide +kernel


end Stage7C.Sign
