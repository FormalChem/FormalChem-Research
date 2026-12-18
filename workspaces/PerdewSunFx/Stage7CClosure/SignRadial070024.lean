import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis066
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignBasis038
import Stage7CClosure.SignColumns070004
import Stage7CClosure.SignColumns070005
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0144 : Job table070 :=
  ⟨Adaptive.basis0401, some columns070_019, values070% Adaptive.basis0401, 0, (0,0,1), 105055357475911444906991704, 1950, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0144 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0144 = true := by decide +kernel

def job070_0145 : Job table070 :=
  ⟨Adaptive.basis0402, some columns070_019, values070% Adaptive.basis0402, 0, (0,0,1), 108967225115626121399356718, 1950, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0145 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0145 = true := by decide +kernel

def job070_0146 : Job table070 :=
  ⟨Adaptive.basis0266, some columns070_019, values070% Adaptive.basis0266, 0, (0,0,1), 18178347885290696321703986, 1951, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0146 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0146 = true := by decide +kernel

def job070_0147 : Job table070 :=
  ⟨Adaptive.basis0267, some columns070_020, values070% Adaptive.basis0267, 0, (0,0,1), 33542421925630485742196335, 1951, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0147 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0147 = true := by decide +kernel

def job070_0148 : Job table070 :=
  ⟨radial0232, some columns070_020, values070% radial0232, 0, (0,0,1), 55423507337253035254348031, 1952, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0148 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0148 = true := by decide +kernel

def job070_0149 : Job table070 :=
  ⟨radial0233, some columns070_020, values070% radial0233, 0, (0,0,1), 64581087091480750303406145, 1953, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0149 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0149 = true := by decide +kernel


end Stage7C.Sign
