import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns069007
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0156 : Job table069 :=
  ⟨Adaptive.basis0091, some columns069_030, values069% Adaptive.basis0091, 0, (0,0,1), 93682583046912583439101413, 1981, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0156 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0156 = true := by decide +kernel

def job069_0157 : Job table069 :=
  ⟨radial0044, some columns069_031, values069% radial0044, 0, (0,0,1), 91277717223458291187456682, 1982, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0157 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0157 = true := by decide +kernel

def job069_0158 : Job table069 :=
  ⟨radial0045, some columns069_031, values069% radial0045, 0, (0,0,1), 113330726420171753018970559, 1983, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0158 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0158 = true := by decide +kernel

def job069_0159 : Job table069 :=
  ⟨Adaptive.basis0608, some columns069_031, values069% Adaptive.basis0608, 0, (0,0,1), 128683944794077942498067162, 1984, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0159 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0159 = true := by decide +kernel

def job069_0160 : Job table069 :=
  ⟨Adaptive.basis0609, some columns069_031, values069% Adaptive.basis0609, 0, (0,0,1), 134256879107984013425377279, 1985, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0160 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0160 = true := by decide +kernel

def job069_0161 : Job table069 :=
  ⟨Adaptive.basis0452, some columns069_031, values069% Adaptive.basis0452, 0, (0,0,1), 2031368470778234680317644, 1985, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0161 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0161 = true := by decide +kernel


end Stage7C.Sign
