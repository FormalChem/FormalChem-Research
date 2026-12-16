import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis024
import Stage7CClosure.SignColumns069001
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069002
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0042 : Job table069 :=
  ⟨radial0080, some columns069_005, values069% radial0080, 0, (0,0,1), 923218365661644315556535374, 1906, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0042 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0042 = true := by decide +kernel

def job069_0043 : Job table069 :=
  ⟨radial0081, some columns069_005, values069% radial0081, 0, (0,0,1), 884656079598057592427745695, 1908, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0043 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0043 = true := by decide +kernel

def job069_0044 : Job table069 :=
  ⟨radial0145, some columns069_005, values069% radial0145, 0, (0,0,1), 1848259367599164231141046346, 1910, [(slice069_002_0, true)]⟩
theorem ok069_0044 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0044 = true := by decide +kernel

def job069_0045 : Job table069 :=
  ⟨radial0146, some columns069_006, values069% radial0146, 0, (0,0,1), 1527918047996973453863879856, 1912, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0045 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0045 = true := by decide +kernel

def job069_0046 : Job table069 :=
  ⟨radial0147, some columns069_006, values069% radial0147, 0, (0,0,1), 1399251032324397423807454260, 1913, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0046 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0046 = true := by decide +kernel

def job069_0047 : Job table069 :=
  ⟨radial0148, some columns069_006, values069% radial0148, 0, (0,0,1), 1228767291019525458209156889, 1914, [(slice069_001_2, true), (slice069_005_0, false)]⟩
theorem ok069_0047 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0047 = true := by decide +kernel


end Stage7C.Sign
