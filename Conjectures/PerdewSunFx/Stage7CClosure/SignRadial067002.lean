import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0012 : Job table067 :=
  ⟨Adaptive.basis0009, some columns067_000, values067% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice067_001_0, true)]⟩
theorem ok067_0012 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0012 = true := by decide +kernel

def job067_0013 : Job table067 :=
  ⟨radial0059, some columns067_001, values067% radial0059, 0, (0,0,1), 276179493549387868857036121465, 1409, [(slice067_001_0, false)]⟩
theorem ok067_0013 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0013 = true := by decide +kernel

def job067_0014 : Job table067 :=
  ⟨radial0000, some columns067_001, values067% radial0000, 0, (0,0,1), 27280230371240125687246831978, 1435, [(slice067_001_0, true)]⟩
theorem ok067_0014 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0014 = true := by decide +kernel

def job067_0015 : Job table067 :=
  ⟨radial0060, some columns067_001, values067% radial0060, 0, (0,0,1), 175435045731755498340446108999, 1461, [(slice067_001_0, true)]⟩
theorem ok067_0015 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0015 = true := by decide +kernel

def job067_0016 : Job table067 :=
  ⟨radial0061, some columns067_001, values067% radial0061, 0, (0,0,1), 210792097765210248038064946632, 1477, [(slice067_001_0, true)]⟩
theorem ok067_0016 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0016 = true := by decide +kernel

def job067_0017 : Job table067 :=
  ⟨Adaptive.basis0010, some columns067_001, values067% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice067_001_0, true)]⟩
theorem ok067_0017 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0017 = true := by decide +kernel


end Stage7C.Sign
