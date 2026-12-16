import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis033
import Stage7CClosure.SignColumns070001
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070002
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0048 : Job table070 :=
  ⟨radial0198, some columns070_004, values070% radial0198, 0, (0,0,1), 2269582630414613610069324983, 1900, [(slice070_002_0, false)]⟩
theorem ok070_0048 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0048 = true := by decide +kernel

def job070_0049 : Job table070 :=
  ⟨radial0199, some columns070_004, values070% radial0199, 0, (0,0,1), 2354915176859690115612345872, 1902, [(slice070_002_0, false)]⟩
theorem ok070_0049 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0049 = true := by decide +kernel

def job070_0050 : Job table070 :=
  ⟨radial0200, some columns070_005, values070% radial0200, 0, (0,0,1), 2175556220798434189830328857, 1903, [(slice070_002_0, false)]⟩
theorem ok070_0050 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0050 = true := by decide +kernel

def job070_0051 : Job table070 :=
  ⟨radial0201, some columns070_005, values070% radial0201, 0, (0,0,1), 2242134170637160467515156974, 1904, [(slice070_002_0, false)]⟩
theorem ok070_0051 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0051 = true := by decide +kernel

def job070_0052 : Job table070 :=
  ⟨radial0080, some columns070_005, values070% radial0080, 0, (0,0,1), 102362556716523467023381982, 1906, [(slice070_001_0, false), (slice070_006_0, true)]⟩
theorem ok070_0052 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0052 = true := by decide +kernel

def job070_0053 : Job table070 :=
  ⟨radial0081, some columns070_005, values070% radial0081, 0, (0,0,1), 299933388531013854859330890, 1908, [(slice070_001_0, false), (slice070_006_0, true)]⟩
theorem ok070_0053 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0053 = true := by decide +kernel


end Stage7C.Sign
