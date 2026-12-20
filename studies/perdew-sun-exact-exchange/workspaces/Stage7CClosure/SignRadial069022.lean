import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis029
import Stage7CClosure.SignColumns069006
import Stage7CClosure.SignColumns069007
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0132 : Job table069 :=
  ⟨Adaptive.basis0170, some columns069_027, values069% Adaptive.basis0170, 0, (0,0,1), 31100123850579158711700827, 1966, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0132 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0132 = true := by decide +kernel

def job069_0133 : Job table069 :=
  ⟨radial0174, some columns069_027, values069% radial0174, 0, (0,0,1), 37995604016580296182530174, 1966, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0133 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0133 = true := by decide +kernel

def job069_0134 : Job table069 :=
  ⟨radial0175, some columns069_027, values069% radial0175, 0, (0,0,1), 43817894505410309205737341, 1967, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0134 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0134 = true := by decide +kernel

def job069_0135 : Job table069 :=
  ⟨Adaptive.basis0646, some columns069_027, values069% Adaptive.basis0646, 0, (0,0,1), 47486560808671867696482236, 1967, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0135 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0135 = true := by decide +kernel

def job069_0136 : Job table069 :=
  ⟨Adaptive.basis0068, some columns069_027, values069% Adaptive.basis0068, 0, (0,0,1), 49559412760763063368216998, 1968, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0136 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0136 = true := by decide +kernel

def job069_0137 : Job table069 :=
  ⟨Adaptive.basis0069, some columns069_028, values069% Adaptive.basis0069, 0, (0,0,1), 44955248994621581209400938, 1969, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0137 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0137 = true := by decide +kernel


end Stage7C.Sign
