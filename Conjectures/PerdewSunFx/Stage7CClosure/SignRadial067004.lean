import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignColumns067001
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0024 : Job table067 :=
  ⟨Adaptive.basis0496, some columns067_003, values067% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice067_001_0, true)]⟩
theorem ok067_0024 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0024 = true := by decide +kernel

def job067_0025 : Job table067 :=
  ⟨radial0110, some columns067_003, values067% radial0110, 0, (0,0,1), 15077535373147792163877346678, 1889, [(slice067_001_0, true)]⟩
theorem ok067_0025 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0025 = true := by decide +kernel

def job067_0026 : Job table067 :=
  ⟨radial0111, some columns067_003, values067% radial0111, 0, (0,0,1), 8310372346473091153883456468, 1891, [(slice067_001_0, true)]⟩
theorem ok067_0026 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0026 = true := by decide +kernel

def job067_0027 : Job table067 :=
  ⟨radial0103, some columns067_003, values067% radial0103, 0, (0,0,1), 5162810759628141114549113221, 1892, [(slice067_001_0, true)]⟩
theorem ok067_0027 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0027 = true := by decide +kernel

def job067_0028 : Job table067 :=
  ⟨radial0104, some columns067_004, values067% radial0104, 0, (0,0,1), 4523691269099489799171965287, 1893, [(slice067_001_0, true)]⟩
theorem ok067_0028 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0028 = true := by decide +kernel

def job067_0029 : Job table067 :=
  ⟨radial0112, some columns067_004, values067% radial0112, 0, (0,0,1), 4522920665542481929390864689, 1895, [(slice067_001_0, true)]⟩
theorem ok067_0029 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0029 = true := by decide +kernel


end Stage7C.Sign
