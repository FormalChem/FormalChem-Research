import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.AdaptiveBasis064
import Stage7CClosure.SignColumns070004
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0126 : Job table070 :=
  ⟨Adaptive.basis0383, some columns070_016, values070% Adaptive.basis0383, 0, (0,0,1), 94046579078973288671251740, 1943, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0126 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0126 = true := by decide +kernel

def job070_0127 : Job table070 :=
  ⟨Adaptive.basis0384, some columns070_016, values070% Adaptive.basis0384, 0, (0,0,1), 93254780398267842589304511, 1944, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0127 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0127 = true := by decide +kernel

def job070_0128 : Job table070 :=
  ⟨Adaptive.basis0385, some columns070_016, values070% Adaptive.basis0385, 0, (0,0,1), 92263831869159210374786086, 1944, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0128 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0128 = true := by decide +kernel

def job070_0129 : Job table070 :=
  ⟨Adaptive.basis0386, some columns070_016, values070% Adaptive.basis0386, 0, (0,0,1), 73460337759471015875758998, 1944, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0129 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0129 = true := by decide +kernel

def job070_0130 : Job table070 :=
  ⟨Adaptive.basis0387, some columns070_016, values070% Adaptive.basis0387, 0, (0,0,1), 75554680849685827703775644, 1945, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0130 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0130 = true := by decide +kernel

def job070_0131 : Job table070 :=
  ⟨Adaptive.basis0388, some columns070_016, values070% Adaptive.basis0388, 0, (0,0,1), 77647158057418012755368014, 1945, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0131 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0131 = true := by decide +kernel


end Stage7C.Sign
