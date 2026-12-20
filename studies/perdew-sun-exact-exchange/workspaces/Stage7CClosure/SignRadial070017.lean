import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.AdaptiveBasis085
import Stage7CClosure.SignColumns070003
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0102 : Job table070 :=
  ⟨Adaptive.basis0509, some columns070_012, values070% Adaptive.basis0509, 0, (0,0,1), 24665234765465847530252219, 1933, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0102 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0102 = true := by decide +kernel

def job070_0103 : Job table070 :=
  ⟨Adaptive.basis0510, some columns070_012, values070% Adaptive.basis0510, 0, (0,0,1), 34402897839830522226920197, 1934, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0103 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0103 = true := by decide +kernel

def job070_0104 : Job table070 :=
  ⟨Adaptive.basis0243, some columns070_013, values070% Adaptive.basis0243, 0, (0,0,1), 29816423539654559638236748, 1934, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0104 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0104 = true := by decide +kernel

def job070_0105 : Job table070 :=
  ⟨Adaptive.basis0244, some columns070_013, values070% Adaptive.basis0244, 0, (0,0,1), 37891856661656457549931323, 1935, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0105 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0105 = true := by decide +kernel

def job070_0106 : Job table070 :=
  ⟨Adaptive.basis0245, some columns070_013, values070% Adaptive.basis0245, 0, (0,0,1), 45229401059484058634964048, 1935, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0106 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0106 = true := by decide +kernel

def job070_0107 : Job table070 :=
  ⟨Adaptive.basis0246, some columns070_013, values070% Adaptive.basis0246, 0, (0,0,1), 52265917160911540198267942, 1936, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0107 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0107 = true := by decide +kernel


end Stage7C.Sign
