import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.SignColumns067005
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0096 : Job table067 :=
  ⟨Adaptive.basis0271, some columns067_021, values067% Adaptive.basis0271, 0, (0,0,1), 75194007437262869066403162, 1955, [(slice067_001_0, false)]⟩
theorem ok067_0096 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0096 = true := by decide +kernel

def job067_0097 : Job table067 :=
  ⟨Adaptive.basis0272, some columns067_021, values067% Adaptive.basis0272, 0, (0,0,1), 71522412411661669999278028, 1955, [(slice067_001_0, false)]⟩
theorem ok067_0097 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0097 = true := by decide +kernel

def job067_0098 : Job table067 :=
  ⟨Adaptive.basis0273, some columns067_022, values067% Adaptive.basis0273, 0, (0,0,1), 65468800256173546842867665, 1956, [(slice067_001_0, false)]⟩
theorem ok067_0098 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0098 = true := by decide +kernel

def job067_0099 : Job table067 :=
  ⟨Adaptive.basis0155, some columns067_022, values067% Adaptive.basis0155, 0, (0,0,1), 63502179331334342979961408, 1957, [(slice067_001_0, false)]⟩
theorem ok067_0099 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0099 = true := by decide +kernel

def job067_0100 : Job table067 :=
  ⟨Adaptive.basis0156, some columns067_023, values067% Adaptive.basis0156, 0, (0,0,1), 32094269975297268030589112, 1957, [(slice067_001_0, false)]⟩
theorem ok067_0100 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0100 = true := by decide +kernel

def job067_0101 : Job table067 :=
  ⟨Adaptive.basis0157, some columns067_023, values067% Adaptive.basis0157, 0, (0,0,1), 36990281491513157794077907, 1958, [(slice067_001_0, false)]⟩
theorem ok067_0101 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0101 = true := by decide +kernel


end Stage7C.Sign
