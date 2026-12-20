import Stage7CClosure.SignBasis019
import Stage7CClosure.SignBasis032
import Stage7CClosure.SignColumns070001
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070002
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0042 : Job table070 :=
  ⟨radial0194, some columns070_004, values070% radial0194, 0, (0,0,1), 4920980059081762480746005505, 1895, [(slice070_002_0, false)]⟩
theorem ok070_0042 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0042 = true := by decide +kernel

def job070_0043 : Job table070 :=
  ⟨radial0195, some columns070_004, values070% radial0195, 0, (0,0,1), 4827822335468475141041101811, 1896, [(slice070_002_0, false)]⟩
theorem ok070_0043 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0043 = true := by decide +kernel

def job070_0044 : Job table070 :=
  ⟨radial0196, some columns070_004, values070% radial0196, 0, (0,0,1), 4710231422811443248928737961, 1896, [(slice070_002_0, false)]⟩
theorem ok070_0044 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0044 = true := by decide +kernel

def job070_0045 : Job table070 :=
  ⟨radial0197, some columns070_004, values070% radial0197, 0, (0,0,1), 4575045052883595690847760333, 1897, [(slice070_002_0, false)]⟩
theorem ok070_0045 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0045 = true := by decide +kernel

def job070_0046 : Job table070 :=
  ⟨radial0114, some columns070_004, values070% radial0114, 0, (0,0,1), 1752829273748557022967446779, 1898, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0046 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0046 = true := by decide +kernel

def job070_0047 : Job table070 :=
  ⟨radial0115, some columns070_004, values070% radial0115, 0, (0,0,1), 2095175328005145368951803923, 1899, [(slice070_002_0, false)]⟩
theorem ok070_0047 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0047 = true := by decide +kernel


end Stage7C.Sign
