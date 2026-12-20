import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0126 : Job table067 :=
  ⟨Adaptive.basis0076, some columns067_029, values067% Adaptive.basis0076, 0, (0,0,1), 77040771504208614316090104, 1972, [(slice067_001_0, false)]⟩
theorem ok067_0126 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0126 = true := by decide +kernel

def job067_0127 : Job table067 :=
  ⟨Adaptive.basis0077, some columns067_029, values067% Adaptive.basis0077, 0, (0,0,1), 82743878182142654152978922, 1973, [(slice067_001_0, false)]⟩
theorem ok067_0127 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0127 = true := by decide +kernel

def job067_0128 : Job table067 :=
  ⟨Adaptive.basis0078, some columns067_029, values067% Adaptive.basis0078, 0, (0,0,1), 87739948853921482544760156, 1973, [(slice067_001_0, false)]⟩
theorem ok067_0128 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0128 = true := by decide +kernel

def job067_0129 : Job table067 :=
  ⟨Adaptive.basis0079, some columns067_029, values067% Adaptive.basis0079, 0, (0,0,1), 92097521455267102971732039, 1974, [(slice067_001_0, false)]⟩
theorem ok067_0129 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0129 = true := by decide +kernel

def job067_0130 : Job table067 :=
  ⟨Adaptive.basis0080, some columns067_029, values067% Adaptive.basis0080, 0, (0,0,1), 93484542331847763169943278, 1974, [(slice067_001_0, false)]⟩
theorem ok067_0130 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0130 = true := by decide +kernel

def job067_0131 : Job table067 :=
  ⟨Adaptive.basis0081, some columns067_029, values067% Adaptive.basis0081, 0, (0,0,1), 93907873140863293795150165, 1975, [(slice067_001_0, false)]⟩
theorem ok067_0131 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0131 = true := by decide +kernel


end Stage7C.Sign
