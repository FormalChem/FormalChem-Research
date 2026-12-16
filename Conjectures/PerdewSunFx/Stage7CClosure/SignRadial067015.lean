import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignColumns067004
import Stage7CClosure.SignColumns067005
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0090 : Job table067 :=
  ⟨Adaptive.basis0266, some columns067_019, values067% Adaptive.basis0266, 0, (0,0,1), 72490775080757747679561032, 1951, [(slice067_001_0, false)]⟩
theorem ok067_0090 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0090 = true := by decide +kernel

def job067_0091 : Job table067 :=
  ⟨Adaptive.basis0267, some columns067_020, values067% Adaptive.basis0267, 0, (0,0,1), 76780427345417254193697472, 1951, [(slice067_001_0, false)]⟩
theorem ok067_0091 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0091 = true := by decide +kernel

def job067_0092 : Job table067 :=
  ⟨Adaptive.basis0268, some columns067_020, values067% Adaptive.basis0268, 0, (0,0,1), 94420610757696725000717059, 1952, [(slice067_001_0, false)]⟩
theorem ok067_0092 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0092 = true := by decide +kernel

def job067_0093 : Job table067 :=
  ⟨Adaptive.basis0403, some columns067_020, values067% Adaptive.basis0403, 0, (0,0,1), 91996268812514822463417489, 1953, [(slice067_001_0, false)]⟩
theorem ok067_0093 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0093 = true := by decide +kernel

def job067_0094 : Job table067 :=
  ⟨Adaptive.basis0404, some columns067_020, values067% Adaptive.basis0404, 0, (0,0,1), 86498015758146550167737956, 1953, [(slice067_001_0, false)]⟩
theorem ok067_0094 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0094 = true := by decide +kernel

def job067_0095 : Job table067 :=
  ⟨Adaptive.basis0270, some columns067_021, values067% Adaptive.basis0270, 0, (0,0,1), 78585742547704192034956590, 1954, [(slice067_001_0, false)]⟩
theorem ok067_0095 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0095 = true := by decide +kernel


end Stage7C.Sign
