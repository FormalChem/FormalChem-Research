import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns069002
import Stage7CClosure.SignColumns069003
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0072 : Job table069 :=
  ⟨radial0087, some columns069_011, values069% radial0087, 0, (0,0,1), 1299712347503232077799682, 1931, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0072 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0072 = true := by decide +kernel

def job069_0073 : Job table069 :=
  ⟨Adaptive.basis0375, some columns069_011, values069% Adaptive.basis0375, 0, (0,0,1), 10233153914377006506952498, 1932, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0073 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0073 = true := by decide +kernel

def job069_0074 : Job table069 :=
  ⟨Adaptive.basis0376, some columns069_011, values069% Adaptive.basis0376, 0, (0,0,1), 15173192145357013185735896, 1932, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0074 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0074 = true := by decide +kernel

def job069_0075 : Job table069 :=
  ⟨Adaptive.basis0377, some columns069_012, values069% Adaptive.basis0377, 0, (0,0,1), 16525065161809125547967032, 1933, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0075 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0075 = true := by decide +kernel

def job069_0076 : Job table069 :=
  ⟨Adaptive.basis0378, some columns069_012, values069% Adaptive.basis0378, 0, (0,0,1), 24765508315841455597127788, 1933, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0076 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0076 = true := by decide +kernel

def job069_0077 : Job table069 :=
  ⟨Adaptive.basis0509, some columns069_012, values069% Adaptive.basis0509, 0, (0,0,1), 32690420496054048921628230, 1933, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0077 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0077 = true := by decide +kernel


end Stage7C.Sign
