import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignBasis031
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0030 : Job table070 :=
  ⟨radial0127, some columns070_003, values070% radial0127, 0, (0,0,1), 115371153032660475515265951906, 1883, [(slice070_002_1, true)]⟩
theorem ok070_0030 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0030 = true := by decide +kernel

def job070_0031 : Job table070 :=
  ⟨radial0077, some columns070_003, values070% radial0077, 0, (0,0,1), 48147598292487644228889281343, 1886, [(slice070_002_1, true)]⟩
theorem ok070_0031 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0031 = true := by decide +kernel

def job070_0032 : Job table070 :=
  ⟨Adaptive.basis0012, some columns070_003, values070% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice070_002_1, true)]⟩
theorem ok070_0032 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0032 = true := by decide +kernel

def job070_0033 : Job table070 :=
  ⟨Adaptive.basis0496, some columns070_003, values070% Adaptive.basis0496, 0, (0,0,1), 10912849900316808873142926449, 1887, [(slice070_002_1, true)]⟩
theorem ok070_0033 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0033 = true := by decide +kernel

def job070_0034 : Job table070 :=
  ⟨radial0190, some columns070_003, values070% radial0190, 0, (0,0,1), 18357535124053555811914448434, 1889, [(slice070_002_1, true)]⟩
theorem ok070_0034 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0034 = true := by decide +kernel

def job070_0035 : Job table070 :=
  ⟨radial0191, some columns070_003, values070% radial0191, 0, (0,0,1), 14053256383420462993548734299, 1890, [(slice070_002_1, true)]⟩
theorem ok070_0035 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0035 = true := by decide +kernel


end Stage7C.Sign
