import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis024
import Stage7CClosure.SignBasis025
import Stage7CClosure.SignColumns069001
import Stage7CClosure.SignColumns069002
import Stage7CClosure.SignWindows069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069003
import Stage7CClosure.SignWindows069004
import Stage7CClosure.SignWindows069005
import Stage7CClosure.SignWindows069006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0048 : Job table069 :=
  ⟨radial0149, some columns069_007, values069% radial0149, 0, (0,0,1), 1025786477895448490448486248, 1915, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0048 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0048 = true := by decide +kernel

def job069_0049 : Job table069 :=
  ⟨radial0150, some columns069_007, values069% radial0150, 0, (0,0,1), 781179301577306570604666276, 1916, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0049 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0049 = true := by decide +kernel

def job069_0050 : Job table069 :=
  ⟨radial0082, some columns069_007, values069% radial0082, 0, (0,0,1), 534079907776606651595615215, 1917, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0050 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0050 = true := by decide +kernel

def job069_0051 : Job table069 :=
  ⟨radial0083, some columns069_008, values069% radial0083, 0, (0,0,1), 189112987119412399595712585, 1918, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0051 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0051 = true := by decide +kernel

def job069_0052 : Job table069 :=
  ⟨radial0067, some columns069_008, values069% radial0067, 0, (0,0,1), 25557793598233566939139671, 1919, [(slice069_000_0, false), (slice069_003_0, false), (slice069_004_0, false), (slice069_006_0, false)]⟩
theorem ok069_0052 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0052 = true := by decide +kernel

def job069_0053 : Job table069 :=
  ⟨radial0151, some columns069_008, values069% radial0151, 0, (0,0,1), 225814713157800688426287312, 1920, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0053 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0053 = true := by decide +kernel


end Stage7C.Sign
