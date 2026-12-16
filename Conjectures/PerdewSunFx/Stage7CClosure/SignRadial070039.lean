import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns070012
import Stage7CClosure.SignColumns070013
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070002
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0234 : Job table070 :=
  ⟨Adaptive.basis0624, some columns070_048, values070% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0234 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0234 = true := by decide +kernel

def job070_0235 : Job table070 :=
  ⟨Adaptive.basis0625, some columns070_049, values070% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0235 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0235 = true := by decide +kernel

def job070_0236 : Job table070 :=
  ⟨Adaptive.basis0121, some columns070_050, values070% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0236 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0236 = true := by decide +kernel

def job070_0237 : Job table070 :=
  ⟨Adaptive.basis0486, some columns070_051, values070% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0237 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0237 = true := by decide +kernel

def job070_0238 : Job table070 :=
  ⟨Adaptive.basis0559, some columns070_052, values070% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice070_002_0, false)]⟩
theorem ok070_0238 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0238 = true := by decide +kernel

def job070_0239 : Job table070 :=
  ⟨Adaptive.basis0342, some columns070_053, values070% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0239 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0239 = true := by decide +kernel


end Stage7C.Sign
