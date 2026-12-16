import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis020
import Stage7CClosure.SignBasis023
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0012 : Job table069 :=
  ⟨Adaptive.basis0009, some columns069_000, values069% Adaptive.basis0009, 0, (0,0,1), 7237127338254489104740799104623, 1292, [(slice069_002_0, true)]⟩
theorem ok069_0012 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0012 = true := by decide +kernel

def job069_0013 : Job table069 :=
  ⟨radial0139, some columns069_001, values069% radial0139, 0, (0,0,1), 539591142199521090475103815168, 1409, [(slice069_002_0, true)]⟩
theorem ok069_0013 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0013 = true := by decide +kernel

def job069_0014 : Job table069 :=
  ⟨radial0140, some columns069_001, values069% radial0140, 0, (0,0,1), 267355200211407343164720319812, 1425, [(slice069_002_0, true)]⟩
theorem ok069_0014 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0014 = true := by decide +kernel

def job069_0015 : Job table069 :=
  ⟨radial0120, some columns069_001, values069% radial0120, 0, (0,0,1), 26101483343685314729166875247, 1435, [(slice069_002_0, true)]⟩
theorem ok069_0015 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0015 = true := by decide +kernel

def job069_0016 : Job table069 :=
  ⟨Adaptive.basis0495, some columns069_001, values069% Adaptive.basis0495, 0, (0,0,1), 141251118771397524812835401231, 1445, [(slice069_002_0, true)]⟩
theorem ok069_0016 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0016 = true := by decide +kernel

def job069_0017 : Job table069 :=
  ⟨radial0060, some columns069_001, values069% radial0060, 0, (0,0,1), 88390024713702371987435246119, 1461, [(slice069_002_0, true)]⟩
theorem ok069_0017 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0017 = true := by decide +kernel


end Stage7C.Sign
