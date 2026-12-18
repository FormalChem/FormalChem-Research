import Stage7CClosure.AdaptiveBasis086
import Stage7CClosure.SignBasis038
import Stage7CClosure.SignColumns070003
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0120 : Job table070 :=
  ⟨radial0230, some columns070_015, values070% radial0230, 0, (0,0,1), 103183385598825573776417113, 1941, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0120 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0120 = true := by decide +kernel

def job070_0121 : Job table070 :=
  ⟨radial0231, some columns070_015, values070% radial0231, 0, (0,0,1), 103759041462866540556218644, 1941, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0121 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0121 = true := by decide +kernel

def job070_0122 : Job table070 :=
  ⟨Adaptive.basis0517, some columns070_015, values070% Adaptive.basis0517, 0, (0,0,1), 64134963786737826027660402, 1942, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0122 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0122 = true := by decide +kernel

def job070_0123 : Job table070 :=
  ⟨Adaptive.basis0518, some columns070_015, values070% Adaptive.basis0518, 0, (0,0,1), 64757751422267922386739024, 1942, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0123 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0123 = true := by decide +kernel

def job070_0124 : Job table070 :=
  ⟨Adaptive.basis0519, some columns070_015, values070% Adaptive.basis0519, 0, (0,0,1), 99563740630385159173257546, 1942, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0124 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0124 = true := by decide +kernel

def job070_0125 : Job table070 :=
  ⟨Adaptive.basis0520, some columns070_015, values070% Adaptive.basis0520, 0, (0,0,1), 97772661355796602945926134, 1943, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0125 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0125 = true := by decide +kernel


end Stage7C.Sign
