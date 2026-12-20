import Stage7CClosure.AdaptiveBasis065
import Stage7CClosure.AdaptiveBasis066
import Stage7CClosure.SignColumns070004
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0138 : Job table070 :=
  ⟨Adaptive.basis0395, some columns070_018, values070% Adaptive.basis0395, 0, (0,0,1), 79495837018254802562020161, 1948, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0138 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0138 = true := by decide +kernel

def job070_0139 : Job table070 :=
  ⟨Adaptive.basis0396, some columns070_018, values070% Adaptive.basis0396, 0, (0,0,1), 84055122215185914522331925, 1948, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0139 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0139 = true := by decide +kernel

def job070_0140 : Job table070 :=
  ⟨Adaptive.basis0397, some columns070_018, values070% Adaptive.basis0397, 0, (0,0,1), 88455331945249791691801175, 1948, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0140 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0140 = true := by decide +kernel

def job070_0141 : Job table070 :=
  ⟨Adaptive.basis0398, some columns070_019, values070% Adaptive.basis0398, 0, (0,0,1), 91448993402064669916938193, 1949, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0141 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0141 = true := by decide +kernel

def job070_0142 : Job table070 :=
  ⟨Adaptive.basis0399, some columns070_019, values070% Adaptive.basis0399, 0, (0,0,1), 96283644601397189544929192, 1949, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0142 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0142 = true := by decide +kernel

def job070_0143 : Job table070 :=
  ⟨Adaptive.basis0400, some columns070_019, values070% Adaptive.basis0400, 0, (0,0,1), 100792245560546456022581712, 1950, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0143 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0143 = true := by decide +kernel


end Stage7C.Sign
