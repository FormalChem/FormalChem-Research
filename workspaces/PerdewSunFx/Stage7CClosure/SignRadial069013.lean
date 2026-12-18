import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis085
import Stage7CClosure.SignColumns069003
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0078 : Job table069 :=
  ⟨Adaptive.basis0510, some columns069_012, values069% Adaptive.basis0510, 0, (0,0,1), 40327430785543039120590380, 1934, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0078 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0078 = true := by decide +kernel

def job069_0079 : Job table069 :=
  ⟨Adaptive.basis0243, some columns069_013, values069% Adaptive.basis0243, 0, (0,0,1), 39300019016405761296106945, 1934, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0079 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0079 = true := by decide +kernel

def job069_0080 : Job table069 :=
  ⟨Adaptive.basis0244, some columns069_013, values069% Adaptive.basis0244, 0, (0,0,1), 46351033866946982477862552, 1935, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0080 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0080 = true := by decide +kernel

def job069_0081 : Job table069 :=
  ⟨Adaptive.basis0245, some columns069_013, values069% Adaptive.basis0245, 0, (0,0,1), 53264905455846238535192790, 1935, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0081 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0081 = true := by decide +kernel

def job069_0082 : Job table069 :=
  ⟨Adaptive.basis0246, some columns069_013, values069% Adaptive.basis0246, 0, (0,0,1), 60077486509967727671786717, 1936, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0082 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0082 = true := by decide +kernel

def job069_0083 : Job table069 :=
  ⟨Adaptive.basis0247, some columns069_013, values069% Adaptive.basis0247, 0, (0,0,1), 66654045928748500539165403, 1936, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0083 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0083 = true := by decide +kernel


end Stage7C.Sign
