import Stage7CClosure.SignBasis023
import Stage7CClosure.SignBasis024
import Stage7CClosure.SignBasis032
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignColumns070001
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0036 : Job table070 :=
  ⟨radial0192, some columns070_003, values070% radial0192, 0, (0,0,1), 10675432992610868192121164627, 1891, [(slice070_002_1, true)]⟩
theorem ok070_0036 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0036 = true := by decide +kernel

def job070_0037 : Job table070 :=
  ⟨radial0193, some columns070_003, values070% radial0193, 0, (0,0,1), 7242951548010938914494852368, 1891, [(slice070_002_0, true)]⟩
theorem ok070_0037 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0037 = true := by decide +kernel

def job070_0038 : Job table070 :=
  ⟨radial0141, some columns070_003, values070% radial0141, 0, (0,0,1), 5720324425236833057208629922, 1892, [(slice070_002_0, true)]⟩
theorem ok070_0038 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0038 = true := by decide +kernel

def job070_0039 : Job table070 :=
  ⟨radial0142, some columns070_003, values070% radial0142, 0, (0,0,1), 5042992394713873455685607016, 1893, [(slice070_002_0, true)]⟩
theorem ok070_0039 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0039 = true := by decide +kernel

def job070_0040 : Job table070 :=
  ⟨radial0143, some columns070_004, values070% radial0143, 0, (0,0,1), 5039977715622568751340312582, 1893, [(slice070_002_0, true)]⟩
theorem ok070_0040 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0040 = true := by decide +kernel

def job070_0041 : Job table070 :=
  ⟨radial0144, some columns070_004, values070% radial0144, 0, (0,0,1), 4993177488601980600999293917, 1894, [(slice070_002_0, false)]⟩
theorem ok070_0041 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0041 = true := by decide +kernel


end Stage7C.Sign
