import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0000 : Job table068 :=
  ⟨Adaptive.basis0000, some columns068_000, values068% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice068_001_0, false)]⟩
theorem ok068_0000 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0000 = true := by decide +kernel

def job068_0001 : Job table068 :=
  ⟨Adaptive.basis0001, some columns068_000, values068% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice068_001_0, false)]⟩
theorem ok068_0001 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0001 = true := by decide +kernel

def job068_0002 : Job table068 :=
  ⟨Adaptive.basis0223, some columns068_000, values068% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice068_001_0, false)]⟩
theorem ok068_0002 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0002 = true := by decide +kernel

def job068_0003 : Job table068 :=
  ⟨Adaptive.basis0027, some columns068_000, values068% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice068_001_0, false)]⟩
theorem ok068_0003 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0003 = true := by decide +kernel

def job068_0004 : Job table068 :=
  ⟨Adaptive.basis0002, some columns068_000, values068% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice068_001_0, false)]⟩
theorem ok068_0004 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0004 = true := by decide +kernel

def job068_0005 : Job table068 :=
  ⟨Adaptive.basis0003, some columns068_000, values068% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice068_001_0, false)]⟩
theorem ok068_0005 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0005 = true := by decide +kernel


end Stage7C.Sign
