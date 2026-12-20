import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0024 : Job table068 :=
  ⟨radial0126, some columns068_003, values068% radial0126, 0, (0,0,1), 308111270639083031906745013157, 1879, [(slice068_001_0, true)]⟩
theorem ok068_0024 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0024 = true := by decide +kernel

def job068_0025 : Job table068 :=
  ⟨radial0127, some columns068_003, values068% radial0127, 0, (0,0,1), 202202966081359807063648312590, 1883, [(slice068_001_0, true)]⟩
theorem ok068_0025 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0025 = true := by decide +kernel

def job068_0026 : Job table068 :=
  ⟨radial0077, some columns068_003, values068% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice068_001_0, true)]⟩
theorem ok068_0026 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0026 = true := by decide +kernel

def job068_0027 : Job table068 :=
  ⟨Adaptive.basis0012, some columns068_003, values068% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice068_001_0, true)]⟩
theorem ok068_0027 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0027 = true := by decide +kernel

def job068_0028 : Job table068 :=
  ⟨Adaptive.basis0496, some columns068_003, values068% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice068_001_0, true)]⟩
theorem ok068_0028 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0028 = true := by decide +kernel

def job068_0029 : Job table068 :=
  ⟨radial0110, some columns068_003, values068% radial0110, 0, (0,0,1), 15057577394333082578790100911, 1889, [(slice068_001_0, true)]⟩
theorem ok068_0029 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0029 = true := by decide +kernel


end Stage7C.Sign
