import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0000 : Job table067 :=
  ⟨Adaptive.basis0000, some columns067_000, values067% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice067_001_0, false)]⟩
theorem ok067_0000 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0000 = true := by decide +kernel

def job067_0001 : Job table067 :=
  ⟨Adaptive.basis0001, some columns067_000, values067% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice067_001_0, false)]⟩
theorem ok067_0001 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0001 = true := by decide +kernel

def job067_0002 : Job table067 :=
  ⟨Adaptive.basis0223, some columns067_000, values067% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice067_001_0, false)]⟩
theorem ok067_0002 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0002 = true := by decide +kernel

def job067_0003 : Job table067 :=
  ⟨Adaptive.basis0027, some columns067_000, values067% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice067_001_0, false)]⟩
theorem ok067_0003 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0003 = true := by decide +kernel

def job067_0004 : Job table067 :=
  ⟨Adaptive.basis0002, some columns067_000, values067% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice067_001_0, false)]⟩
theorem ok067_0004 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0004 = true := by decide +kernel

def job067_0005 : Job table067 :=
  ⟨Adaptive.basis0003, some columns067_000, values067% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice067_001_0, false)]⟩
theorem ok067_0005 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0005 = true := by decide +kernel


end Stage7C.Sign
