import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignColumns069003
import Stage7CClosure.SignColumns069004
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0090 : Job table069 :=
  ⟨Adaptive.basis0251, some columns069_014, values069% Adaptive.basis0251, 0, (0,0,1), 32901641800020024927774634, 1939, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0090 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0090 = true := by decide +kernel

def job069_0091 : Job table069 :=
  ⟨Adaptive.basis0252, some columns069_015, values069% Adaptive.basis0252, 0, (0,0,1), 49707178251623854646008347, 1940, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0091 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0091 = true := by decide +kernel

def job069_0092 : Job table069 :=
  ⟨Adaptive.basis0253, some columns069_015, values069% Adaptive.basis0253, 0, (0,0,1), 68881526209491898460309257, 1941, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0092 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0092 = true := by decide +kernel

def job069_0093 : Job table069 :=
  ⟨Adaptive.basis0382, some columns069_015, values069% Adaptive.basis0382, 0, (0,0,1), 74454111029599515389882629, 1942, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0093 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0093 = true := by decide +kernel

def job069_0094 : Job table069 :=
  ⟨Adaptive.basis0255, some columns069_015, values069% Adaptive.basis0255, 0, (0,0,1), 72223002756425507982664027, 1942, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0094 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0094 = true := by decide +kernel

def job069_0095 : Job table069 :=
  ⟨Adaptive.basis0256, some columns069_016, values069% Adaptive.basis0256, 0, (0,0,1), 60363829156658049512256323, 1943, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0095 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0095 = true := by decide +kernel


end Stage7C.Sign
