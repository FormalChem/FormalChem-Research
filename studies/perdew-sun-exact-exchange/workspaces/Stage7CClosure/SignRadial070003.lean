import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis030
import Stage7CClosure.SignBasis031
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0018 : Job table070 :=
  ⟨radial0060, some columns070_001, values070% radial0060, 0, (0,0,1), 13949269171376067311217568229, 1461, [(slice070_002_1, true)]⟩
theorem ok070_0018 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0018 = true := by decide +kernel

def job070_0019 : Job table070 :=
  ⟨radial0061, some columns070_001, values070% radial0061, 0, (0,0,1), 206196101019665464591379726578, 1477, [(slice070_002_1, true)]⟩
theorem ok070_0019 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0019 = true := by decide +kernel

def job070_0020 : Job table070 :=
  ⟨Adaptive.basis0010, some columns070_001, values070% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice070_002_1, false)]⟩
theorem ok070_0020 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0020 = true := by decide +kernel

def job070_0021 : Job table070 :=
  ⟨radial0184, some columns070_001, values070% radial0184, 0, (0,0,1), 1379401344086587013722301785263, 1640, [(slice070_002_1, false)]⟩
theorem ok070_0021 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0021 = true := by decide +kernel

def job070_0022 : Job table070 :=
  ⟨radial0185, some columns070_001, values070% radial0185, 0, (0,0,1), 245785419667767949718779971228, 1670, [(slice070_002_1, false)]⟩
theorem ok070_0022 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0022 = true := by decide +kernel

def job070_0023 : Job table070 :=
  ⟨radial0186, some columns070_001, values070% radial0186, 0, (0,0,1), 213732147964015959742935981842, 1700, [(slice070_002_1, false)]⟩
theorem ok070_0023 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0023 = true := by decide +kernel


end Stage7C.Sign
