import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0204 : Job table069 :=
  ⟨Adaptive.basis0135, some columns069_000, values069% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0204 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0204 = true := by decide +kernel

def job069_0205 : Job table069 :=
  ⟨Adaptive.basis0492, some columns069_000, values069% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0205 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0205 = true := by decide +kernel

def job069_0206 : Job table069 :=
  ⟨Adaptive.basis0136, some columns069_000, values069% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0206 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0206 = true := by decide +kernel

def job069_0207 : Job table069 :=
  ⟨Adaptive.basis0137, some columns069_000, values069% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0207 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0207 = true := by decide +kernel

def job069_0208 : Job table069 :=
  ⟨Adaptive.basis0138, some columns069_000, values069% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0208 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0208 = true := by decide +kernel

def job069_0209 : Job table069 :=
  ⟨Adaptive.basis0347, some columns069_000, values069% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0209 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0209 = true := by decide +kernel


end Stage7C.Sign
