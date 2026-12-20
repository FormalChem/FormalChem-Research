import Stage7CClosure.AdaptiveBasis089
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis027
import Stage7CClosure.SignColumns069006
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0120 : Job table069 :=
  ⟨Adaptive.basis0535, some columns069_024, values069% Adaptive.basis0535, 0, (0,0,1), 50525059895385920320353419, 1959, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0120 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0120 = true := by decide +kernel

def job069_0121 : Job table069 :=
  ⟨Adaptive.basis0645, some columns069_024, values069% Adaptive.basis0645, 0, (0,0,1), 59827721666273118380191347, 1959, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0121 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0121 = true := by decide +kernel

def job069_0122 : Job table069 :=
  ⟨radial0164, some columns069_024, values069% radial0164, 0, (0,0,1), 67640054010692367920626622, 1960, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0122 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0122 = true := by decide +kernel

def job069_0123 : Job table069 :=
  ⟨radial0165, some columns069_025, values069% radial0165, 0, (0,0,1), 73885336024092542594681322, 1960, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0123 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0123 = true := by decide +kernel

def job069_0124 : Job table069 :=
  ⟨radial0166, some columns069_025, values069% radial0166, 0, (0,0,1), 78065579428263969121991237, 1961, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0124 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0124 = true := by decide +kernel

def job069_0125 : Job table069 :=
  ⟨radial0167, some columns069_025, values069% radial0167, 0, (0,0,1), 76792412826960789335034893, 1962, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0125 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0125 = true := by decide +kernel


end Stage7C.Sign
