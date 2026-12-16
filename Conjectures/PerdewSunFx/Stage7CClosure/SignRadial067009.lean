import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns067002
import Stage7CClosure.SignWindows067000
import Stage7CClosure.SignWindows067002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0054 : Job table067 :=
  ⟨Adaptive.basis0234, some columns067_010, values067% Adaptive.basis0234, 0, (0,0,1), 79681414448874066523689409, 1926, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0054 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0054 = true := by decide +kernel

def job067_0055 : Job table067 :=
  ⟨Adaptive.basis0235, some columns067_010, values067% Adaptive.basis0235, 0, (0,0,1), 76014634233835013087184912, 1927, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0055 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0055 = true := by decide +kernel

def job067_0056 : Job table067 :=
  ⟨Adaptive.basis0505, some columns067_010, values067% Adaptive.basis0505, 0, (0,0,1), 72174002813767660533239379, 1927, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0056 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0056 = true := by decide +kernel

def job067_0057 : Job table067 :=
  ⟨Adaptive.basis0506, some columns067_010, values067% Adaptive.basis0506, 0, (0,0,1), 68383669722213726979454330, 1928, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0057 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0057 = true := by decide +kernel

def job067_0058 : Job table067 :=
  ⟨Adaptive.basis0507, some columns067_011, values067% Adaptive.basis0507, 0, (0,0,1), 46172961105626722320643509, 1928, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0058 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0058 = true := by decide +kernel

def job067_0059 : Job table067 :=
  ⟨Adaptive.basis0508, some columns067_011, values067% Adaptive.basis0508, 0, (0,0,1), 48292645307488010295173322, 1929, [(slice067_000_0, false), (slice067_002_0, false)]⟩
theorem ok067_0059 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0059 = true := by decide +kernel


end Stage7C.Sign
