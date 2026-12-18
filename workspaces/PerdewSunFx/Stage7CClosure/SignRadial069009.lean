import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignBasis025
import Stage7CClosure.SignColumns069002
import Stage7CClosure.SignWindows069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069003
import Stage7CClosure.SignWindows069004
import Stage7CClosure.SignWindows069006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0054 : Job table069 :=
  ⟨radial0152, some columns069_008, values069% radial0152, 0, (0,0,1), 121680269584978423311159679, 1921, [(slice069_001_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0054 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0054 = true := by decide +kernel

def job069_0055 : Job table069 :=
  ⟨radial0084, some columns069_008, values069% radial0084, 0, (0,0,1), 21283305473294408691402389, 1921, [(slice069_000_0, false), (slice069_003_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0055 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0055 = true := by decide +kernel

def job069_0056 : Job table069 :=
  ⟨radial0085, some columns069_008, values069% radial0085, 0, (0,0,1), 39271394396481109784846710, 1922, [(slice069_000_0, false), (slice069_003_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0056 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0056 = true := by decide +kernel

def job069_0057 : Job table069 :=
  ⟨radial0069, some columns069_008, values069% radial0069, 0, (0,0,1), 49150093923446458266548453, 1922, [(slice069_001_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0057 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0057 = true := by decide +kernel

def job069_0058 : Job table069 :=
  ⟨radial0070, some columns069_008, values069% radial0070, 0, (0,0,1), 58672947254849455757380240, 1923, [(slice069_001_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0058 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0058 = true := by decide +kernel

def job069_0059 : Job table069 :=
  ⟨Adaptive.basis0228, some columns069_009, values069% Adaptive.basis0228, 0, (0,0,1), 36883244750170407400840521, 1923, [(slice069_001_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0059 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0059 = true := by decide +kernel


end Stage7C.Sign
