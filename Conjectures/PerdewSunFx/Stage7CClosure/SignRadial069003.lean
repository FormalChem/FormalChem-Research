import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis020
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0018 : Job table069 :=
  ⟨radial0061, some columns069_001, values069% radial0061, 0, (0,0,1), 207961145332616365015196188593, 1477, [(slice069_002_0, true)]⟩
theorem ok069_0018 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0018 = true := by decide +kernel

def job069_0019 : Job table069 :=
  ⟨Adaptive.basis0010, some columns069_001, values069% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice069_002_0, true)]⟩
theorem ok069_0019 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0019 = true := by decide +kernel

def job069_0020 : Job table069 :=
  ⟨radial0121, some columns069_001, values069% radial0121, 0, (0,0,1), 208113520236578988466390606502, 1640, [(slice069_002_0, false)]⟩
theorem ok069_0020 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0020 = true := by decide +kernel

def job069_0021 : Job table069 :=
  ⟨radial0122, some columns069_001, values069% radial0122, 0, (0,0,1), 22801127065503236230721395190, 1700, [(slice069_002_0, false)]⟩
theorem ok069_0021 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0021 = true := by decide +kernel

def job069_0022 : Job table069 :=
  ⟨radial0123, some columns069_001, values069% radial0123, 0, (0,0,1), 63761342127323817203471552349, 1729, [(slice069_002_0, false)]⟩
theorem ok069_0022 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0022 = true := by decide +kernel

def job069_0023 : Job table069 :=
  ⟨radial0124, some columns069_001, values069% radial0124, 0, (0,0,1), 382472156662287162378113795551, 1761, [(slice069_002_0, false)]⟩
theorem ok069_0023 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0023 = true := by decide +kernel


end Stage7C.Sign
