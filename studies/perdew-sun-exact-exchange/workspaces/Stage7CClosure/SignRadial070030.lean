import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis029
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis040
import Stage7CClosure.SignColumns070006
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0180 : Job table070 :=
  ⟨radial0243, some columns070_027, values070% radial0243, 0, (0,0,1), 61334265070832670289721578, 1967, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0180 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0180 = true := by decide +kernel

def job070_0181 : Job table070 :=
  ⟨radial0244, some columns070_027, values070% radial0244, 0, (0,0,1), 63020605253646585050939710, 1967, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0181 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0181 = true := by decide +kernel

def job070_0182 : Job table070 :=
  ⟨Adaptive.basis0646, some columns070_027, values070% Adaptive.basis0646, 0, (0,0,1), 2100201123551844511550860, 1967, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0182 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0182 = true := by decide +kernel

def job070_0183 : Job table070 :=
  ⟨Adaptive.basis0068, some columns070_027, values070% Adaptive.basis0068, 0, (0,0,1), 8202629450918717531699212, 1968, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0183 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0183 = true := by decide +kernel

def job070_0184 : Job table070 :=
  ⟨radial0245, some columns070_028, values070% radial0245, 0, (0,0,1), 78749023164128728728065834, 1969, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0184 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0184 = true := by decide +kernel

def job070_0185 : Job table070 :=
  ⟨Adaptive.basis0177, some columns070_028, values070% Adaptive.basis0177, 0, (0,0,1), 80491498824818642628487386, 1969, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0185 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0185 = true := by decide +kernel


end Stage7C.Sign
