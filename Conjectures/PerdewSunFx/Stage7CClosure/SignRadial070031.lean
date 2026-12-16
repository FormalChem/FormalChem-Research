import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.SignBasis041
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0186 : Job table070 :=
  ⟨radial0246, some columns070_028, values070% radial0246, 0, (0,0,1), 82256771716361403586717414, 1970, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0186 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0186 = true := by decide +kernel

def job070_0187 : Job table070 :=
  ⟨radial0247, some columns070_028, values070% radial0247, 0, (0,0,1), 84072458402614698091375641, 1970, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0187 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0187 = true := by decide +kernel

def job070_0188 : Job table070 :=
  ⟨Adaptive.basis0073, some columns070_028, values070% Adaptive.basis0073, 0, (0,0,1), 831381794372483117137019, 1971, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0188 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0188 = true := by decide +kernel

def job070_0189 : Job table070 :=
  ⟨Adaptive.basis0074, some columns070_028, values070% Adaptive.basis0074, 0, (0,0,1), 2961453608696384579838472, 1971, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0189 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0189 = true := by decide +kernel

def job070_0190 : Job table070 :=
  ⟨radial0248, some columns070_029, values070% radial0248, 0, (0,0,1), 58188491263945847724731904, 1972, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0190 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0190 = true := by decide +kernel

def job070_0191 : Job table070 :=
  ⟨radial0249, some columns070_029, values070% radial0249, 0, (0,0,1), 69914323929297964170940757, 1972, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0191 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0191 = true := by decide +kernel


end Stage7C.Sign
