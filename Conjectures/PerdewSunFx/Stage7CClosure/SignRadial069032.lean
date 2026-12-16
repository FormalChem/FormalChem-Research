import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0192 : Job table069 :=
  ⟨radial0102, some columns069_000, values069% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0192 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0192 = true := by decide +kernel

def job069_0193 : Job table069 :=
  ⟨Adaptive.basis0128, some columns069_000, values069% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0193 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0193 = true := by decide +kernel

def job069_0194 : Job table069 :=
  ⟨Adaptive.basis0129, some columns069_000, values069% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0194 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0194 = true := by decide +kernel

def job069_0195 : Job table069 :=
  ⟨Adaptive.basis0344, some columns069_000, values069% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0195 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0195 = true := by decide +kernel

def job069_0196 : Job table069 :=
  ⟨Adaptive.basis0221, some columns069_000, values069% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0196 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0196 = true := by decide +kernel

def job069_0197 : Job table069 :=
  ⟨Adaptive.basis0345, some columns069_000, values069% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0197 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0197 = true := by decide +kernel


end Stage7C.Sign
