import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns069011
import Stage7CClosure.SignColumns069012
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0180 : Job table069 :=
  ⟨Adaptive.basis0553, some columns069_045, values069% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0180 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0180 = true := by decide +kernel

def job069_0181 : Job table069 :=
  ⟨Adaptive.basis0554, some columns069_046, values069% Adaptive.basis0554, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0181 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0181 = true := by decide +kernel

def job069_0182 : Job table069 :=
  ⟨radial0076, some columns069_047, values069% radial0076, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0182 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0182 = true := by decide +kernel

def job069_0183 : Job table069 :=
  ⟨radial0039, some columns069_047, values069% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0183 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0183 = true := by decide +kernel

def job069_0184 : Job table069 :=
  ⟨Adaptive.basis0624, some columns069_048, values069% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0184 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0184 = true := by decide +kernel

def job069_0185 : Job table069 :=
  ⟨Adaptive.basis0625, some columns069_049, values069% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0185 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0185 = true := by decide +kernel


end Stage7C.Sign
