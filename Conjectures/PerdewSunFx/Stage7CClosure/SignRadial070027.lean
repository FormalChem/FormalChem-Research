import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis027
import Stage7CClosure.SignBasis039
import Stage7CClosure.SignColumns070006
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0162 : Job table070 :=
  ⟨Adaptive.basis0645, some columns070_024, values070% Adaptive.basis0645, 0, (0,0,1), 3638603086733853846714883, 1959, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0162 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0162 = true := by decide +kernel

def job070_0163 : Job table070 :=
  ⟨radial0164, some columns070_024, values070% radial0164, 0, (0,0,1), 15417809632144657864111293, 1960, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0163 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0163 = true := by decide +kernel

def job070_0164 : Job table070 :=
  ⟨radial0165, some columns070_025, values070% radial0165, 0, (0,0,1), 24900914162233043198856739, 1960, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0164 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0164 = true := by decide +kernel

def job070_0165 : Job table070 :=
  ⟨radial0166, some columns070_025, values070% radial0166, 0, (0,0,1), 32110004357925146882501070, 1961, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0165 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0165 = true := by decide +kernel

def job070_0166 : Job table070 :=
  ⟨radial0167, some columns070_025, values070% radial0167, 0, (0,0,1), 31135430229709718276412941, 1962, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0166 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0166 = true := by decide +kernel

def job070_0167 : Job table070 :=
  ⟨radial0235, some columns070_025, values070% radial0235, 0, (0,0,1), 65875055097270815204741203, 1962, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0167 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0167 = true := by decide +kernel


end Stage7C.Sign
