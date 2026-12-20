import Stage7CClosure.AdaptiveBasis099
import Stage7CClosure.SignBasis026
import Stage7CClosure.SignColumns070002
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0090 : Job table070 :=
  ⟨radial0156, some columns070_011, values070% radial0156, 0, (0,0,1), 113622416917840341747600406, 1928, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0090 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0090 = true := by decide +kernel

def job070_0091 : Job table070 :=
  ⟨radial0157, some columns070_011, values070% radial0157, 0, (0,0,1), 113496156353966903839900166, 1929, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0091 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0091 = true := by decide +kernel

def job070_0092 : Job table070 :=
  ⟨radial0158, some columns070_011, values070% radial0158, 0, (0,0,1), 112066051409474771365702589, 1929, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0092 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0092 = true := by decide +kernel

def job070_0093 : Job table070 :=
  ⟨radial0159, some columns070_011, values070% radial0159, 0, (0,0,1), 110434575636899985031690791, 1929, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0093 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0093 = true := by decide +kernel

def job070_0094 : Job table070 :=
  ⟨Adaptive.basis0597, some columns070_011, values070% Adaptive.basis0597, 0, (0,0,1), 107940274584399502922136654, 1930, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0094 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0094 = true := by decide +kernel

def job070_0095 : Job table070 :=
  ⟨Adaptive.basis0598, some columns070_011, values070% Adaptive.basis0598, 0, (0,0,1), 102785948201019890559017933, 1930, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0095 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0095 = true := by decide +kernel


end Stage7C.Sign
