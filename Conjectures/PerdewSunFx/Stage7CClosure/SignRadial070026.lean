import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.AdaptiveBasis068
import Stage7CClosure.AdaptiveBasis088
import Stage7CClosure.AdaptiveBasis089
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignColumns070005
import Stage7CClosure.SignColumns070006
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0156 : Job table070 :=
  ⟨Adaptive.basis0407, some columns070_023, values070% Adaptive.basis0407, 0, (0,0,1), 44175790252738844461400978, 1957, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0156 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0156 = true := by decide +kernel

def job070_0157 : Job table070 :=
  ⟨Adaptive.basis0408, some columns070_023, values070% Adaptive.basis0408, 0, (0,0,1), 46082512688433239182504678, 1958, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0157 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0157 = true := by decide +kernel

def job070_0158 : Job table070 :=
  ⟨Adaptive.basis0533, some columns070_023, values070% Adaptive.basis0533, 0, (0,0,1), 47943655201774684247047562, 1958, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0158 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0158 = true := by decide +kernel

def job070_0159 : Job table070 :=
  ⟨Adaptive.basis0534, some columns070_023, values070% Adaptive.basis0534, 0, (0,0,1), 49765629340624708314897553, 1958, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0159 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0159 = true := by decide +kernel

def job070_0160 : Job table070 :=
  ⟨Adaptive.basis0643, some columns070_024, values070% Adaptive.basis0643, 0, (0,0,1), 51271488249600197781844548, 1959, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0160 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0160 = true := by decide +kernel

def job070_0161 : Job table070 :=
  ⟨Adaptive.basis0644, some columns070_024, values070% Adaptive.basis0644, 0, (0,0,1), 53148471803632990136721497, 1959, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0161 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0161 = true := by decide +kernel


end Stage7C.Sign
