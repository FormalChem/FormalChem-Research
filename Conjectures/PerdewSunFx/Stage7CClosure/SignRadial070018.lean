import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.AdaptiveBasis085
import Stage7CClosure.SignColumns070003
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0108 : Job table070 :=
  ⟨Adaptive.basis0247, some columns070_013, values070% Adaptive.basis0247, 0, (0,0,1), 58977707848509711426974010, 1936, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0108 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0108 = true := by decide +kernel

def job070_0109 : Job table070 :=
  ⟨Adaptive.basis0248, some columns070_014, values070% Adaptive.basis0248, 0, (0,0,1), 56777603659880957071104981, 1936, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0109 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0109 = true := by decide +kernel

def job070_0110 : Job table070 :=
  ⟨Adaptive.basis0380, some columns070_014, values070% Adaptive.basis0380, 0, (0,0,1), 65999733792385156384547315, 1937, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0110 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0110 = true := by decide +kernel

def job070_0111 : Job table070 :=
  ⟨Adaptive.basis0381, some columns070_014, values070% Adaptive.basis0381, 0, (0,0,1), 74303892021419836576675263, 1937, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0111 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0111 = true := by decide +kernel

def job070_0112 : Job table070 :=
  ⟨Adaptive.basis0511, some columns070_014, values070% Adaptive.basis0511, 0, (0,0,1), 81770975223092136665083770, 1938, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0112 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0112 = true := by decide +kernel

def job070_0113 : Job table070 :=
  ⟨Adaptive.basis0512, some columns070_014, values070% Adaptive.basis0512, 0, (0,0,1), 87980756096597009791623350, 1938, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0113 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0113 = true := by decide +kernel


end Stage7C.Sign
