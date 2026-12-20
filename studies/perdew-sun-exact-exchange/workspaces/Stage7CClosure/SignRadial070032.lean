import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignBasis041
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0192 : Job table070 :=
  ⟨radial0250, some columns070_029, values070% radial0250, 0, (0,0,1), 80607114331206942867247389, 1973, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0192 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0192 = true := by decide +kernel

def job070_0193 : Job table070 :=
  ⟨Adaptive.basis0078, some columns070_029, values070% Adaptive.basis0078, 0, (0,0,1), 2018519127029474750179551, 1973, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0193 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0193 = true := by decide +kernel

def job070_0194 : Job table070 :=
  ⟨Adaptive.basis0079, some columns070_029, values070% Adaptive.basis0079, 0, (0,0,1), 10535641314606923191226032, 1974, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0194 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0194 = true := by decide +kernel

def job070_0195 : Job table070 :=
  ⟨Adaptive.basis0080, some columns070_029, values070% Adaptive.basis0080, 0, (0,0,1), 17240692268952354172063208, 1974, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0195 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0195 = true := by decide +kernel

def job070_0196 : Job table070 :=
  ⟨Adaptive.basis0081, some columns070_029, values070% Adaptive.basis0081, 0, (0,0,1), 19619048056717333685963022, 1975, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0196 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0196 = true := by decide +kernel

def job070_0197 : Job table070 :=
  ⟨Adaptive.basis0082, some columns070_029, values070% Adaptive.basis0082, 0, (0,0,1), 21774784308141779926020059, 1975, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0197 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0197 = true := by decide +kernel


end Stage7C.Sign
