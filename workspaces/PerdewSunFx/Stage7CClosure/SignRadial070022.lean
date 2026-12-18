import Stage7CClosure.AdaptiveBasis064
import Stage7CClosure.AdaptiveBasis065
import Stage7CClosure.SignColumns070004
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0132 : Job table070 :=
  ⟨Adaptive.basis0389, some columns070_016, values070% Adaptive.basis0389, 0, (0,0,1), 79934004000460370435458358, 1946, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0132 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0132 = true := by decide +kernel

def job070_0133 : Job table070 :=
  ⟨Adaptive.basis0390, some columns070_016, values070% Adaptive.basis0390, 0, (0,0,1), 82291643697479703897745552, 1946, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0133 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0133 = true := by decide +kernel

def job070_0134 : Job table070 :=
  ⟨Adaptive.basis0391, some columns070_017, values070% Adaptive.basis0391, 0, (0,0,1), 83880689955041772310833399, 1946, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0134 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0134 = true := by decide +kernel

def job070_0135 : Job table070 :=
  ⟨Adaptive.basis0392, some columns070_017, values070% Adaptive.basis0392, 0, (0,0,1), 87005582650002628842098563, 1947, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0135 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0135 = true := by decide +kernel

def job070_0136 : Job table070 :=
  ⟨Adaptive.basis0393, some columns070_017, values070% Adaptive.basis0393, 0, (0,0,1), 90008786640258340333308678, 1947, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0136 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0136 = true := by decide +kernel

def job070_0137 : Job table070 :=
  ⟨Adaptive.basis0394, some columns070_018, values070% Adaptive.basis0394, 0, (0,0,1), 74793648589734819488862523, 1947, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0137 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0137 = true := by decide +kernel


end Stage7C.Sign
