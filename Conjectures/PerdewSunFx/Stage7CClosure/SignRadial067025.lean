import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns067008
import Stage7CClosure.SignColumns067009
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0150 : Job table067 :=
  ⟨radial0119, some columns067_034, values067% radial0119, 0, (0,0,1), 22394149223280926488847718, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0150 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0150 = true := by decide +kernel

def job067_0151 : Job table067 :=
  ⟨Adaptive.basis0550, some columns067_034, values067% Adaptive.basis0550, 0, (0,0,1), 6872381223040822038248511, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0151 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0151 = true := by decide +kernel

def job067_0152 : Job table067 :=
  ⟨Adaptive.basis0455, some columns067_035, values067% Adaptive.basis0455, 0, (0,0,1), 24812008012375247446022275, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0152 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0152 = true := by decide +kernel

def job067_0153 : Job table067 :=
  ⟨Adaptive.basis0456, some columns067_035, values067% Adaptive.basis0456, 0, (0,0,1), 41618932413412103349320827, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0153 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0153 = true := by decide +kernel

def job067_0154 : Job table067 :=
  ⟨radial0071, some columns067_036, values067% radial0071, 0, (0,0,1), 34480253836760561855526303, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0154 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0154 = true := by decide +kernel

def job067_0155 : Job table067 :=
  ⟨radial0072, some columns067_036, values067% radial0072, 0, (0,0,1), 44452740924338119500207678, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0155 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0155 = true := by decide +kernel


end Stage7C.Sign
