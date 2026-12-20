import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignBasis029
import Stage7CClosure.SignColumns069007
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0144 : Job table069 :=
  ⟨Adaptive.basis0076, some columns069_029, values069% Adaptive.basis0076, 0, (0,0,1), 49426154224738030423078287, 1972, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0144 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0144 = true := by decide +kernel

def job069_0145 : Job table069 :=
  ⟨Adaptive.basis0077, some columns069_029, values069% Adaptive.basis0077, 0, (0,0,1), 55557795268698393075360200, 1973, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0145 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0145 = true := by decide +kernel

def job069_0146 : Job table069 :=
  ⟨Adaptive.basis0078, some columns069_029, values069% Adaptive.basis0078, 0, (0,0,1), 60987675015299721959561038, 1973, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0146 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0146 = true := by decide +kernel

def job069_0147 : Job table069 :=
  ⟨Adaptive.basis0079, some columns069_029, values069% Adaptive.basis0079, 0, (0,0,1), 65780499332907350224852738, 1974, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0147 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0147 = true := by decide +kernel

def job069_0148 : Job table069 :=
  ⟨Adaptive.basis0080, some columns069_029, values069% Adaptive.basis0080, 0, (0,0,1), 69511054822509518618196101, 1974, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0148 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0148 = true := by decide +kernel

def job069_0149 : Job table069 :=
  ⟨radial0176, some columns069_029, values069% radial0176, 0, (0,0,1), 2177098030280710622885757, 1975, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0149 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0149 = true := by decide +kernel


end Stage7C.Sign
