import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.SignColumns067003
import Stage7CClosure.SignColumns067004
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0078 : Job table067 :=
  ⟨Adaptive.basis0254, some columns067_015, values067% Adaptive.basis0254, 0, (0,0,1), 38708237179467674642412410, 1942, [(slice067_001_0, false)]⟩
theorem ok067_0078 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0078 = true := by decide +kernel

def job067_0079 : Job table067 :=
  ⟨Adaptive.basis0255, some columns067_015, values067% Adaptive.basis0255, 0, (0,0,1), 81049503487332169473964655, 1942, [(slice067_001_0, false)]⟩
theorem ok067_0079 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0079 = true := by decide +kernel

def job067_0080 : Job table067 :=
  ⟨Adaptive.basis0256, some columns067_016, values067% Adaptive.basis0256, 0, (0,0,1), 84813004409907351498125531, 1943, [(slice067_001_0, false)]⟩
theorem ok067_0080 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0080 = true := by decide +kernel

def job067_0081 : Job table067 :=
  ⟨Adaptive.basis0257, some columns067_016, values067% Adaptive.basis0257, 0, (0,0,1), 35200079644577576184066728, 1944, [(slice067_001_0, false)]⟩
theorem ok067_0081 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0081 = true := by decide +kernel

def job067_0082 : Job table067 :=
  ⟨Adaptive.basis0258, some columns067_016, values067% Adaptive.basis0258, 0, (0,0,1), 36427609896331840558288331, 1945, [(slice067_001_0, false)]⟩
theorem ok067_0082 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0082 = true := by decide +kernel

def job067_0083 : Job table067 :=
  ⟨Adaptive.basis0259, some columns067_016, values067% Adaptive.basis0259, 0, (0,0,1), 37382090333491722916289047, 1946, [(slice067_001_0, false)]⟩
theorem ok067_0083 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0083 = true := by decide +kernel


end Stage7C.Sign
