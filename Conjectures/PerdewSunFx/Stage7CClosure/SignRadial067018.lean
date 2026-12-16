import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.SignColumns067006
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0108 : Job table067 :=
  ⟨Adaptive.basis0164, some columns067_026, values067% Adaptive.basis0164, 0, (0,0,1), 41573426129498906824091585, 1962, [(slice067_001_0, false)]⟩
theorem ok067_0108 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0108 = true := by decide +kernel

def job067_0109 : Job table067 :=
  ⟨Adaptive.basis0165, some columns067_026, values067% Adaptive.basis0165, 0, (0,0,1), 44492736769824952137603497, 1963, [(slice067_001_0, false)]⟩
theorem ok067_0109 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0109 = true := by decide +kernel

def job067_0110 : Job table067 :=
  ⟨Adaptive.basis0166, some columns067_026, values067% Adaptive.basis0166, 0, (0,0,1), 47038792776316306483679563, 1963, [(slice067_001_0, false)]⟩
theorem ok067_0110 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0110 = true := by decide +kernel

def job067_0111 : Job table067 :=
  ⟨Adaptive.basis0167, some columns067_026, values067% Adaptive.basis0167, 0, (0,0,1), 49254007019728497925930288, 1964, [(slice067_001_0, false)]⟩
theorem ok067_0111 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0111 = true := by decide +kernel

def job067_0112 : Job table067 :=
  ⟨Adaptive.basis0168, some columns067_026, values067% Adaptive.basis0168, 0, (0,0,1), 51197764455451712743123838, 1965, [(slice067_001_0, false)]⟩
theorem ok067_0112 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0112 = true := by decide +kernel

def job067_0113 : Job table067 :=
  ⟨Adaptive.basis0169, some columns067_027, values067% Adaptive.basis0169, 0, (0,0,1), 22910383509516060771121831, 1965, [(slice067_001_0, false)]⟩
theorem ok067_0113 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0113 = true := by decide +kernel


end Stage7C.Sign
