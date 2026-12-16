import Stage7CClosure.AdaptiveBasis089
import Stage7CClosure.SignBasis039
import Stage7CClosure.SignBasis040
import Stage7CClosure.SignColumns070006
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0174 : Job table070 :=
  ⟨Adaptive.basis0536, some columns070_027, values070% Adaptive.basis0536, 0, (0,0,1), 48493597653420635397808998, 1965, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0174 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0174 = true := by decide +kernel

def job070_0175 : Job table070 :=
  ⟨Adaptive.basis0537, some columns070_027, values070% Adaptive.basis0537, 0, (0,0,1), 100357365047435194208519135, 1965, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0175 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0175 = true := by decide +kernel

def job070_0176 : Job table070 :=
  ⟨radial0239, some columns070_027, values070% radial0239, 0, (0,0,1), 102392942083936913865824137, 1966, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0176 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0176 = true := by decide +kernel

def job070_0177 : Job table070 :=
  ⟨radial0240, some columns070_027, values070% radial0240, 0, (0,0,1), 104302338335518828680985714, 1966, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0177 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0177 = true := by decide +kernel

def job070_0178 : Job table070 :=
  ⟨radial0241, some columns070_027, values070% radial0241, 0, (0,0,1), 106080322050719884181769477, 1966, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0178 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0178 = true := by decide +kernel

def job070_0179 : Job table070 :=
  ⟨radial0242, some columns070_027, values070% radial0242, 0, (0,0,1), 59534739326187442550936340, 1967, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0179 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0179 = true := by decide +kernel


end Stage7C.Sign
