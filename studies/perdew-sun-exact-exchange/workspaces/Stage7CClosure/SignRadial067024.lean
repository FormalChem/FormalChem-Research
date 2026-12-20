import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns067007
import Stage7CClosure.SignColumns067008
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0144 : Job table067 :=
  ⟨Adaptive.basis0609, some columns067_031, values067% Adaptive.basis0609, 0, (0,0,1), 80271187101173690221878144, 1985, [(slice067_001_0, false)]⟩
theorem ok067_0144 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0144 = true := by decide +kernel

def job067_0145 : Job table067 :=
  ⟨Adaptive.basis0610, some columns067_031, values067% Adaptive.basis0610, 0, (0,0,1), 84040713940818936975360865, 1985, [(slice067_001_0, false)]⟩
theorem ok067_0145 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0145 = true := by decide +kernel

def job067_0146 : Job table067 :=
  ⟨Adaptive.basis0611, some columns067_032, values067% Adaptive.basis0611, 0, (0,0,1), 76394408314842617400704285, 1986, [(slice067_001_0, false)]⟩
theorem ok067_0146 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0146 = true := by decide +kernel

def job067_0147 : Job table067 :=
  ⟨Adaptive.basis0612, some columns067_032, values067% Adaptive.basis0612, 0, (0,0,1), 46794572732579313089206697, 1987, [(slice067_001_0, false)]⟩
theorem ok067_0147 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0147 = true := by decide +kernel

def job067_0148 : Job table067 :=
  ⟨Adaptive.basis0613, some columns067_033, values067% Adaptive.basis0613, 0, (0,0,1), 63753079314890925249118075, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0148 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0148 = true := by decide +kernel

def job067_0149 : Job table067 :=
  ⟨radial0118, some columns067_033, values067% radial0118, 0, (0,0,1), 5608581926155232162605141, 1988, [(slice067_001_0, false)]⟩
theorem ok067_0149 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0149 = true := by decide +kernel


end Stage7C.Sign
