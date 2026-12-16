import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0246 : Job table070 :=
  ⟨Adaptive.basis0221, some columns070_000, values070% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0246 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0246 = true := by decide +kernel

def job070_0247 : Job table070 :=
  ⟨Adaptive.basis0345, some columns070_000, values070% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0247 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0247 = true := by decide +kernel

def job070_0248 : Job table070 :=
  ⟨Adaptive.basis0491, some columns070_000, values070% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0248 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0248 = true := by decide +kernel

def job070_0249 : Job table070 :=
  ⟨Adaptive.basis0222, some columns070_000, values070% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0249 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0249 = true := by decide +kernel

def job070_0250 : Job table070 :=
  ⟨Adaptive.basis0132, some columns070_000, values070% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0250 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0250 = true := by decide +kernel

def job070_0251 : Job table070 :=
  ⟨Adaptive.basis0133, some columns070_000, values070% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0251 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0251 = true := by decide +kernel


end Stage7C.Sign
