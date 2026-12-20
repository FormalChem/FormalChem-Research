import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns067006
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0114 : Job table067 :=
  ⟨Adaptive.basis0170, some columns067_027, values067% Adaptive.basis0170, 0, (0,0,1), 59671686337035557627318650, 1966, [(slice067_001_0, false)]⟩
theorem ok067_0114 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0114 = true := by decide +kernel

def job067_0115 : Job table067 :=
  ⟨Adaptive.basis0171, some columns067_027, values067% Adaptive.basis0171, 0, (0,0,1), 39866897626921703140559389, 1966, [(slice067_001_0, false)]⟩
theorem ok067_0115 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0115 = true := by decide +kernel

def job067_0116 : Job table067 :=
  ⟨Adaptive.basis0172, some columns067_027, values067% Adaptive.basis0172, 0, (0,0,1), 46959318627544200633061390, 1967, [(slice067_001_0, false)]⟩
theorem ok067_0116 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0116 = true := by decide +kernel

def job067_0117 : Job table067 :=
  ⟨Adaptive.basis0276, some columns067_027, values067% Adaptive.basis0276, 0, (0,0,1), 53212620709771473574998676, 1967, [(slice067_001_0, false)]⟩
theorem ok067_0117 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0117 = true := by decide +kernel

def job067_0118 : Job table067 :=
  ⟨Adaptive.basis0277, some columns067_027, values067% Adaptive.basis0277, 0, (0,0,1), 58264047044921291653333662, 1968, [(slice067_001_0, false)]⟩
theorem ok067_0118 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0118 = true := by decide +kernel

def job067_0119 : Job table067 :=
  ⟨Adaptive.basis0069, some columns067_028, values067% Adaptive.basis0069, 0, (0,0,1), 82138216877584702366763271, 1969, [(slice067_001_0, false)]⟩
theorem ok067_0119 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0119 = true := by decide +kernel


end Stage7C.Sign
