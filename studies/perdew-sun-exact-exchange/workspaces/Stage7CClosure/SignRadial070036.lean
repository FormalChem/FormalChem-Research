import Stage7CClosure.SignBasis019
import Stage7CClosure.SignBasis022
import Stage7CClosure.SignBasis029
import Stage7CClosure.SignBasis030
import Stage7CClosure.SignColumns070008
import Stage7CClosure.SignColumns070009
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0216 : Job table070 :=
  ⟨radial0119, some columns070_034, values070% radial0119, 0, (0,0,1), 90124225170845181925628814, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0216 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0216 = true := by decide +kernel

def job070_0217 : Job table070 :=
  ⟨radial0135, some columns070_034, values070% radial0135, 0, (0,0,1), 122358471387192922542073446, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0217 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0217 = true := by decide +kernel

def job070_0218 : Job table070 :=
  ⟨radial0136, some columns070_035, values070% radial0136, 0, (0,0,1), 118204707343651300547389030, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0218 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0218 = true := by decide +kernel

def job070_0219 : Job table070 :=
  ⟨radial0178, some columns070_035, values070% radial0178, 0, (0,0,1), 114050943300109678552704614, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0219 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0219 = true := by decide +kernel

def job070_0220 : Job table070 :=
  ⟨radial0179, some columns070_036, values070% radial0179, 0, (0,0,1), 87749897907694572547621493, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0220 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0220 = true := by decide +kernel

def job070_0221 : Job table070 :=
  ⟨radial0180, some columns070_036, values070% radial0180, 0, (0,0,1), 105743415213026434563335782, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0221 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0221 = true := by decide +kernel


end Stage7C.Sign
