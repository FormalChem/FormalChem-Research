import Stage7CClosure.AdaptiveBasis085
import Stage7CClosure.AdaptiveBasis086
import Stage7CClosure.SignBasis038
import Stage7CClosure.SignColumns070003
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0114 : Job table070 :=
  ⟨Adaptive.basis0513, some columns070_014, values070% Adaptive.basis0513, 0, (0,0,1), 92647139218437708547465774, 1939, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0114 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0114 = true := by decide +kernel

def job070_0115 : Job table070 :=
  ⟨Adaptive.basis0514, some columns070_014, values070% Adaptive.basis0514, 0, (0,0,1), 96727722511685659080006146, 1939, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0115 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0115 = true := by decide +kernel

def job070_0116 : Job table070 :=
  ⟨Adaptive.basis0515, some columns070_014, values070% Adaptive.basis0515, 0, (0,0,1), 100409789852383217423459770, 1939, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0116 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0116 = true := by decide +kernel

def job070_0117 : Job table070 :=
  ⟨Adaptive.basis0516, some columns070_015, values070% Adaptive.basis0516, 0, (0,0,1), 97221918939031496523973435, 1940, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0117 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0117 = true := by decide +kernel

def job070_0118 : Job table070 :=
  ⟨radial0228, some columns070_015, values070% radial0228, 0, (0,0,1), 99800929091422044523762551, 1940, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0118 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0118 = true := by decide +kernel

def job070_0119 : Job table070 :=
  ⟨radial0229, some columns070_015, values070% radial0229, 0, (0,0,1), 101771276202248790703382869, 1941, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0119 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0119 = true := by decide +kernel


end Stage7C.Sign
