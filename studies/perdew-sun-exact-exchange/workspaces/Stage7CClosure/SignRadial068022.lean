import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns068007
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0132 : Job table068 :=
  ⟨Adaptive.basis0090, some columns068_030, values068% Adaptive.basis0090, 0, (0,0,1), 88928116987600929315532167, 1980, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0132 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0132 = true := by decide +kernel

def job068_0133 : Job table068 :=
  ⟨Adaptive.basis0091, some columns068_030, values068% Adaptive.basis0091, 0, (0,0,1), 94423273858512587698123732, 1981, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0133 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0133 = true := by decide +kernel

def job068_0134 : Job table068 :=
  ⟨radial0044, some columns068_031, values068% radial0044, 0, (0,0,1), 67948266193125152324047724, 1982, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0134 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0134 = true := by decide +kernel

def job068_0135 : Job table068 :=
  ⟨radial0045, some columns068_031, values068% radial0045, 0, (0,0,1), 89888340101944954238812899, 1983, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0135 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0135 = true := by decide +kernel

def job068_0136 : Job table068 :=
  ⟨Adaptive.basis0608, some columns068_031, values068% Adaptive.basis0608, 0, (0,0,1), 106073618064452972543708462, 1984, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0136 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0136 = true := by decide +kernel

def job068_0137 : Job table068 :=
  ⟨Adaptive.basis0609, some columns068_031, values068% Adaptive.basis0609, 0, (0,0,1), 115014279504997427234435982, 1985, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0137 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0137 = true := by decide +kernel


end Stage7C.Sign
