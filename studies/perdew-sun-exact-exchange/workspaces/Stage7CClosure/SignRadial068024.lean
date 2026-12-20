import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis022
import Stage7CClosure.SignColumns068008
import Stage7CClosure.SignColumns068009
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0144 : Job table068 :=
  ⟨radial0135, some columns068_034, values068% radial0135, 0, (0,0,1), 90227373261668273781988350, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0144 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0144 = true := by decide +kernel

def job068_0145 : Job table068 :=
  ⟨radial0136, some columns068_035, values068% radial0136, 0, (0,0,1), 82478851416522554626520099, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0145 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0145 = true := by decide +kernel

def job068_0146 : Job table068 :=
  ⟨Adaptive.basis0456, some columns068_035, values068% Adaptive.basis0456, 0, (0,0,1), 12524471064345132689949939, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0146 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0146 = true := by decide +kernel

def job068_0147 : Job table068 :=
  ⟨radial0071, some columns068_036, values068% radial0071, 0, (0,0,1), 15822541410839765019186563, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0147 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0147 = true := by decide +kernel

def job068_0148 : Job table068 :=
  ⟨radial0072, some columns068_036, values068% radial0072, 0, (0,0,1), 23081814017550603679500402, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0148 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0148 = true := by decide +kernel

def job068_0149 : Job table068 :=
  ⟨radial0073, some columns068_037, values068% radial0073, 0, (0,0,1), 8860507664493244430753770, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0149 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0149 = true := by decide +kernel


end Stage7C.Sign
