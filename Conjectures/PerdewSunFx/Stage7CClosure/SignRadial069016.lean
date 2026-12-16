import Stage7CClosure.AdaptiveBasis065
import Stage7CClosure.AdaptiveBasis100
import Stage7CClosure.SignBasis026
import Stage7CClosure.SignBasis027
import Stage7CClosure.SignColumns069004
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0096 : Job table069 :=
  ⟨radial0160, some columns069_016, values069% radial0160, 0, (0,0,1), 63931231671114988814496144, 1944, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0096 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0096 = true := by decide +kernel

def job069_0097 : Job table069 :=
  ⟨radial0161, some columns069_016, values069% radial0161, 0, (0,0,1), 62320180793905491220945774, 1945, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0097 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0097 = true := by decide +kernel

def job069_0098 : Job table069 :=
  ⟨radial0162, some columns069_016, values069% radial0162, 0, (0,0,1), 57290744730622892101089711, 1946, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0098 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0098 = true := by decide +kernel

def job069_0099 : Job table069 :=
  ⟨radial0163, some columns069_017, values069% radial0163, 0, (0,0,1), 45984325641025783320886714, 1946, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0099 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0099 = true := by decide +kernel

def job069_0100 : Job table069 :=
  ⟨Adaptive.basis0602, some columns069_017, values069% Adaptive.basis0602, 0, (0,0,1), 46216084681324562976054413, 1947, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0100 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0100 = true := by decide +kernel

def job069_0101 : Job table069 :=
  ⟨Adaptive.basis0395, some columns069_018, values069% Adaptive.basis0395, 0, (0,0,1), 78896031910339663486991826, 1948, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0101 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0101 = true := by decide +kernel


end Stage7C.Sign
