import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis096
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis023
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0012 : Job table070 :=
  ⟨Adaptive.basis0009, some columns070_000, values070% Adaptive.basis0009, 0, (0,0,1), 3598021962054254550508160804225, 1292, [(slice070_002_1, true)]⟩
theorem ok070_0012 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0012 = true := by decide +kernel

def job070_0013 : Job table070 :=
  ⟨radial0139, some columns070_001, values070% radial0139, 0, (0,0,1), 453957346348851209979065801668, 1409, [(slice070_002_1, true)]⟩
theorem ok070_0013 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0013 = true := by decide +kernel

def job070_0014 : Job table070 :=
  ⟨radial0140, some columns070_001, values070% radial0140, 0, (0,0,1), 180697283935661500195468849001, 1425, [(slice070_002_1, true)]⟩
theorem ok070_0014 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0014 = true := by decide +kernel

def job070_0015 : Job table070 :=
  ⟨Adaptive.basis0581, some columns070_001, values070% Adaptive.basis0581, 0, (0,0,1), 192254332222364591739229399613, 1435, [(slice070_002_1, true)]⟩
theorem ok070_0015 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0015 = true := by decide +kernel

def job070_0016 : Job table070 :=
  ⟨Adaptive.basis0582, some columns070_001, values070% Adaptive.basis0582, 0, (0,0,1), 176948956068689967592287843659, 1440, [(slice070_002_1, true)]⟩
theorem ok070_0016 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0016 = true := by decide +kernel

def job070_0017 : Job table070 :=
  ⟨Adaptive.basis0495, some columns070_001, values070% Adaptive.basis0495, 0, (0,0,1), 60358245897367700853053039386, 1445, [(slice070_002_1, true)]⟩
theorem ok070_0017 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0017 = true := by decide +kernel


end Stage7C.Sign
