import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0198 : Job table070 :=
  ⟨Adaptive.basis0083, some columns070_029, values070% Adaptive.basis0083, 0, (0,0,1), 112265678589301210316939573, 1976, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0198 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0198 = true := by decide +kernel

def job070_0199 : Job table070 :=
  ⟨Adaptive.basis0084, some columns070_029, values070% Adaptive.basis0084, 0, (0,0,1), 115113458571381875324249017, 1976, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0199 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0199 = true := by decide +kernel

def job070_0200 : Job table070 :=
  ⟨Adaptive.basis0085, some columns070_030, values070% Adaptive.basis0085, 0, (0,0,1), 99460715561357846759037717, 1977, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0200 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0200 = true := by decide +kernel

def job070_0201 : Job table070 :=
  ⟨Adaptive.basis0086, some columns070_030, values070% Adaptive.basis0086, 0, (0,0,1), 108333282646190252115517497, 1977, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0201 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0201 = true := by decide +kernel

def job070_0202 : Job table070 :=
  ⟨Adaptive.basis0087, some columns070_030, values070% Adaptive.basis0087, 0, (0,0,1), 116385558153572876907145706, 1978, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0202 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0202 = true := by decide +kernel

def job070_0203 : Job table070 :=
  ⟨Adaptive.basis0088, some columns070_030, values070% Adaptive.basis0088, 0, (0,0,1), 123693826688304526104508137, 1978, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0203 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0203 = true := by decide +kernel


end Stage7C.Sign
