import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis025
import Stage7CClosure.SignColumns069002
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0060 : Job table069 :=
  ⟨Adaptive.basis0229, some columns069_009, values069% Adaptive.basis0229, 0, (0,0,1), 54225392587388097950633703, 1924, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0060 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0060 = true := by decide +kernel

def job069_0061 : Job table069 :=
  ⟨Adaptive.basis0230, some columns069_009, values069% Adaptive.basis0230, 0, (0,0,1), 69398386485123377841864653, 1924, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0061 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0061 = true := by decide +kernel

def job069_0062 : Job table069 :=
  ⟨Adaptive.basis0231, some columns069_009, values069% Adaptive.basis0231, 0, (0,0,1), 82645668101943408197346692, 1925, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0062 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0062 = true := by decide +kernel

def job069_0063 : Job table069 :=
  ⟨radial0153, some columns069_009, values069% radial0153, 0, (0,0,1), 93974887612903048327076960, 1925, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0063 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0063 = true := by decide +kernel

def job069_0064 : Job table069 :=
  ⟨Adaptive.basis0233, some columns069_010, values069% Adaptive.basis0233, 0, (0,0,1), 3556820312347119413256216, 1926, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0064 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0064 = true := by decide +kernel

def job069_0065 : Job table069 :=
  ⟨radial0154, some columns069_010, values069% radial0154, 0, (0,0,1), 7853165554926567746926808, 1926, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0065 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0065 = true := by decide +kernel


end Stage7C.Sign
