import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0198 : Job table069 :=
  ⟨Adaptive.basis0491, some columns069_000, values069% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0198 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0198 = true := by decide +kernel

def job069_0199 : Job table069 :=
  ⟨Adaptive.basis0222, some columns069_000, values069% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0199 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0199 = true := by decide +kernel

def job069_0200 : Job table069 :=
  ⟨Adaptive.basis0132, some columns069_000, values069% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0200 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0200 = true := by decide +kernel

def job069_0201 : Job table069 :=
  ⟨Adaptive.basis0133, some columns069_000, values069% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0201 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0201 = true := by decide +kernel

def job069_0202 : Job table069 :=
  ⟨Adaptive.basis0346, some columns069_000, values069% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0202 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0202 = true := by decide +kernel

def job069_0203 : Job table069 :=
  ⟨Adaptive.basis0134, some columns069_000, values069% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0203 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0203 = true := by decide +kernel


end Stage7C.Sign
