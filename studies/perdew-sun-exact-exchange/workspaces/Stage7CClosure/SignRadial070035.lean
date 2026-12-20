import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignBasis029
import Stage7CClosure.SignBasis041
import Stage7CClosure.SignColumns070007
import Stage7CClosure.SignColumns070008
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0210 : Job table070 :=
  ⟨Adaptive.basis0609, some columns070_031, values070% Adaptive.basis0609, 0, (0,0,1), 111380047845198324886688660, 1985, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0210 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0210 = true := by decide +kernel

def job070_0211 : Job table070 :=
  ⟨Adaptive.basis0610, some columns070_031, values070% Adaptive.basis0610, 0, (0,0,1), 113423498749352392510084390, 1985, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0211 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0211 = true := by decide +kernel

def job070_0212 : Job table070 :=
  ⟨Adaptive.basis0611, some columns070_032, values070% Adaptive.basis0611, 0, (0,0,1), 112286168198586239635155240, 1986, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0212 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0212 = true := by decide +kernel

def job070_0213 : Job table070 :=
  ⟨radial0177, some columns070_032, values070% radial0177, 0, (0,0,1), 123192551295727707376583734, 1987, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0213 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0213 = true := by decide +kernel

def job070_0214 : Job table070 :=
  ⟨radial0251, some columns070_033, values070% radial0251, 0, (0,0,1), 132742881496046977528784486, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0214 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0214 = true := by decide +kernel

def job070_0215 : Job table070 :=
  ⟨radial0118, some columns070_033, values070% radial0118, 0, (0,0,1), 85143467835904328134022984, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0215 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0215 = true := by decide +kernel


end Stage7C.Sign
