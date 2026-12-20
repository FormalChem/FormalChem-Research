import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0204 : Job table070 :=
  ⟨Adaptive.basis0089, some columns070_030, values070% Adaptive.basis0089, 0, (0,0,1), 36942884993487186017733333, 1979, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0204 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0204 = true := by decide +kernel

def job070_0205 : Job table070 :=
  ⟨Adaptive.basis0090, some columns070_030, values070% Adaptive.basis0090, 0, (0,0,1), 58436133693872783388243821, 1980, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0205 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0205 = true := by decide +kernel

def job070_0206 : Job table070 :=
  ⟨Adaptive.basis0091, some columns070_030, values070% Adaptive.basis0091, 0, (0,0,1), 72115753981279811651512592, 1981, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0206 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0206 = true := by decide +kernel

def job070_0207 : Job table070 :=
  ⟨radial0044, some columns070_031, values070% radial0044, 0, (0,0,1), 50021990195749646622687452, 1982, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0207 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0207 = true := by decide +kernel

def job070_0208 : Job table070 :=
  ⟨radial0045, some columns070_031, values070% radial0045, 0, (0,0,1), 85283096582305051617596671, 1983, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0208 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0208 = true := by decide +kernel

def job070_0209 : Job table070 :=
  ⟨Adaptive.basis0608, some columns070_031, values070% Adaptive.basis0608, 0, (0,0,1), 105378459846859288756841442, 1984, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0209 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0209 = true := by decide +kernel


end Stage7C.Sign
