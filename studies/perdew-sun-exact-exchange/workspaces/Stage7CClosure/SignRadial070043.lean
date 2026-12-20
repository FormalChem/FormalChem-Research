import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070002
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0258 : Job table070 :=
  ⟨Adaptive.basis0138, some columns070_000, values070% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0258 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0258 = true := by decide +kernel

def job070_0259 : Job table070 :=
  ⟨Adaptive.basis0347, some columns070_000, values070% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0259 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0259 = true := by decide +kernel

def job070_0260 : Job table070 :=
  ⟨Adaptive.basis0139, some columns070_000, values070% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0260 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0260 = true := by decide +kernel

def job070_0261 : Job table070 :=
  ⟨Adaptive.basis0026, some columns070_000, values070% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0261 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0261 = true := by decide +kernel

def part070_0262 : Part table070 := (139810112, 0, (0,0,1), .inr [(slice070_002_0, false)])
theorem ok070_0262 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 134217728 0 part070_0262 = true := by decide +kernel

def part070_0263 : Part table070 := (223696192, 0, (0,0,1), .inr [(slice070_001_0, false), (slice070_006_0, false)])
theorem ok070_0263 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 181753152 0 part070_0263 = true := by decide +kernel


end Stage7C.Sign
