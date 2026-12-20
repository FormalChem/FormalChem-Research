import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignColumns070013
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0240 : Job table070 :=
  ⟨Adaptive.basis0487, some columns070_054, values070% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0240 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0240 = true := by decide +kernel

def job070_0241 : Job table070 :=
  ⟨radial0101, some columns070_000, values070% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0241 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0241 = true := by decide +kernel

def job070_0242 : Job table070 :=
  ⟨radial0102, some columns070_000, values070% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0242 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0242 = true := by decide +kernel

def job070_0243 : Job table070 :=
  ⟨Adaptive.basis0128, some columns070_000, values070% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0243 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0243 = true := by decide +kernel

def job070_0244 : Job table070 :=
  ⟨Adaptive.basis0129, some columns070_000, values070% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0244 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0244 = true := by decide +kernel

def job070_0245 : Job table070 :=
  ⟨Adaptive.basis0344, some columns070_000, values070% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0245 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0245 = true := by decide +kernel


end Stage7C.Sign
