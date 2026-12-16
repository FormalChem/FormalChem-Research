import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis020
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0024 : Job table069 :=
  ⟨radial0125, some columns069_002, values069% radial0125, 0, (0,0,1), 449041274435209642373210610994, 1788, [(slice069_002_0, false)]⟩
theorem ok069_0024 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0024 = true := by decide +kernel

def job069_0025 : Job table069 :=
  ⟨radial0126, some columns069_003, values069% radial0126, 0, (0,0,1), 262499345811661736021641265932, 1879, [(slice069_002_0, true)]⟩
theorem ok069_0025 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0025 = true := by decide +kernel

def job069_0026 : Job table069 :=
  ⟨radial0127, some columns069_003, values069% radial0127, 0, (0,0,1), 179500176983849354226597315268, 1883, [(slice069_002_0, true)]⟩
theorem ok069_0026 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0026 = true := by decide +kernel

def job069_0027 : Job table069 :=
  ⟨radial0077, some columns069_003, values069% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice069_002_0, true)]⟩
theorem ok069_0027 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0027 = true := by decide +kernel

def job069_0028 : Job table069 :=
  ⟨Adaptive.basis0012, some columns069_003, values069% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice069_002_0, true)]⟩
theorem ok069_0028 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0028 = true := by decide +kernel

def job069_0029 : Job table069 :=
  ⟨Adaptive.basis0496, some columns069_003, values069% Adaptive.basis0496, 0, (0,0,1), 22511809830560882741137262794, 1887, [(slice069_002_0, true)]⟩
theorem ok069_0029 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0029 = true := by decide +kernel


end Stage7C.Sign
