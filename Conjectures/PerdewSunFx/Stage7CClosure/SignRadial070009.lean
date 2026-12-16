import Stage7CClosure.SignBasis024
import Stage7CClosure.SignBasis033
import Stage7CClosure.SignColumns070001
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070002
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070006
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0054 : Job table070 :=
  ⟨radial0145, some columns070_005, values070% radial0145, 0, (0,0,1), 1759510473358871294130299183, 1910, [(slice070_002_0, true)]⟩
theorem ok070_0054 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0054 = true := by decide +kernel

def job070_0055 : Job table070 :=
  ⟨radial0146, some columns070_006, values070% radial0146, 0, (0,0,1), 1427189887328006623575016729, 1912, [(slice070_002_0, true)]⟩
theorem ok070_0055 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0055 = true := by decide +kernel

def job070_0056 : Job table070 :=
  ⟨radial0147, some columns070_006, values070% radial0147, 0, (0,0,1), 1263385617689597073602133649, 1913, [(slice070_001_0, true), (slice070_006_0, true)]⟩
theorem ok070_0056 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0056 = true := by decide +kernel

def job070_0057 : Job table070 :=
  ⟨radial0148, some columns070_006, values070% radial0148, 0, (0,0,1), 1060533832270703493787171162, 1914, [(slice070_001_0, true), (slice070_006_0, true)]⟩
theorem ok070_0057 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0057 = true := by decide +kernel

def job070_0058 : Job table070 :=
  ⟨radial0149, some columns070_007, values070% radial0149, 0, (0,0,1), 798095598182634129717159806, 1915, [(slice070_001_0, true), (slice070_005_0, true), (slice070_010_0, true)]⟩
theorem ok070_0058 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0058 = true := by decide +kernel

def job070_0059 : Job table070 :=
  ⟨radial0202, some columns070_007, values070% radial0202, 0, (0,0,1), 1037727442323608743171993938, 1916, [(slice070_001_0, true), (slice070_006_0, true)]⟩
theorem ok070_0059 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0059 = true := by decide +kernel


end Stage7C.Sign
