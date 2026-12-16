import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.AdaptiveBasis088
import Stage7CClosure.AdaptiveBasis100
import Stage7CClosure.SignBasis039
import Stage7CClosure.SignColumns070005
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070006
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0150 : Job table070 :=
  ⟨radial0234, some columns070_020, values070% radial0234, 0, (0,0,1), 65465014293877846315136469, 1953, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0150 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0150 = true := by decide +kernel

def job070_0151 : Job table070 :=
  ⟨Adaptive.basis0603, some columns070_021, values070% Adaptive.basis0603, 0, (0,0,1), 59593040446002806662365538, 1954, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0151 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0151 = true := by decide +kernel

def job070_0152 : Job table070 :=
  ⟨Adaptive.basis0405, some columns070_021, values070% Adaptive.basis0405, 0, (0,0,1), 58467573383903085316046508, 1955, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0152 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0152 = true := by decide +kernel

def job070_0153 : Job table070 :=
  ⟨Adaptive.basis0406, some columns070_021, values070% Adaptive.basis0406, 0, (0,0,1), 56087166256654850264900501, 1955, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0153 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0153 = true := by decide +kernel

def job070_0154 : Job table070 :=
  ⟨Adaptive.basis0531, some columns070_022, values070% Adaptive.basis0531, 0, (0,0,1), 49681808418169215610899217, 1956, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0154 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0154 = true := by decide +kernel

def job070_0155 : Job table070 :=
  ⟨Adaptive.basis0532, some columns070_022, values070% Adaptive.basis0532, 0, (0,0,1), 48446905061099754554435755, 1957, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0155 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0155 = true := by decide +kernel


end Stage7C.Sign
