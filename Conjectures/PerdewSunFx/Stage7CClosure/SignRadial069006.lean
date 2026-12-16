import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns069001
import Stage7CClosure.SignWindows069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069002
import Stage7CClosure.SignWindows069003
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0036 : Job table069 :=
  ⟨radial0112, some columns069_004, values069% radial0112, 0, (0,0,1), 3097616755759116015723419494, 1895, [(slice069_001_0, true), (slice069_005_0, false)]⟩
theorem ok069_0036 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0036 = true := by decide +kernel

def job069_0037 : Job table069 :=
  ⟨radial0113, some columns069_004, values069% radial0113, 0, (0,0,1), 3304436958302018978642804084, 1896, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0037 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0037 = true := by decide +kernel

def job069_0038 : Job table069 :=
  ⟨radial0114, some columns069_004, values069% radial0114, 0, (0,0,1), 3354502392347691625729489913, 1898, [(slice069_002_0, true)]⟩
theorem ok069_0038 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0038 = true := by decide +kernel

def job069_0039 : Job table069 :=
  ⟨radial0115, some columns069_004, values069% radial0115, 0, (0,0,1), 3247061165416253058688933347, 1899, [(slice069_002_0, true)]⟩
theorem ok069_0039 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0039 = true := by decide +kernel

def job069_0040 : Job table069 :=
  ⟨radial0078, some columns069_004, values069% radial0078, 0, (0,0,1), 99197224993528832952163713, 1900, [(slice069_000_0, false), (slice069_003_0, false), (slice069_005_0, false)]⟩
theorem ok069_0040 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0040 = true := by decide +kernel

def job069_0041 : Job table069 :=
  ⟨radial0079, some columns069_005, values069% radial0079, 0, (0,0,1), 239792927428085654994051847, 1903, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0041 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0041 = true := by decide +kernel


end Stage7C.Sign
