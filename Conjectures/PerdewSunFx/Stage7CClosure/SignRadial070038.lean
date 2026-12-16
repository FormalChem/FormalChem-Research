import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis023
import Stage7CClosure.SignBasis042
import Stage7CClosure.SignColumns070010
import Stage7CClosure.SignColumns070011
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0228 : Job table070 :=
  ⟨radial0138, some columns070_043, values070% radial0138, 0, (0,0,1), 43436954559902104643069542, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0228 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0228 = true := by decide +kernel

def job070_0229 : Job table070 :=
  ⟨radial0100, some columns070_043, values070% radial0100, 0, (0,0,1), 26821898385735616664331878, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0229 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0229 = true := by decide +kernel

def job070_0230 : Job table070 :=
  ⟨radial0038, some columns070_044, values070% radial0038, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0230 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0230 = true := by decide +kernel

def job070_0231 : Job table070 :=
  ⟨Adaptive.basis0553, some columns070_045, values070% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0231 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0231 = true := by decide +kernel

def job070_0232 : Job table070 :=
  ⟨radial0252, some columns070_046, values070% radial0252, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0232 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0232 = true := by decide +kernel

def job070_0233 : Job table070 :=
  ⟨radial0039, some columns070_047, values070% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0233 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0233 = true := by decide +kernel


end Stage7C.Sign
