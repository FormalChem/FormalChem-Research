import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns068007
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0126 : Job table068 :=
  ⟨radial0037, some columns068_029, values068% radial0037, 0, (0,0,1), 18657185638862181187775811, 1974, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0126 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0126 = true := by decide +kernel

def job068_0127 : Job table068 :=
  ⟨Adaptive.basis0647, some columns068_029, values068% Adaptive.basis0647, 0, (0,0,1), 20308503626671275592060036, 1975, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0127 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0127 = true := by decide +kernel

def job068_0128 : Job table068 :=
  ⟨radial0041, some columns068_029, values068% radial0041, 0, (0,0,1), 51035932244587537681783751, 1976, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0128 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0128 = true := by decide +kernel

def job068_0129 : Job table068 :=
  ⟨radial0042, some columns068_030, values068% radial0042, 0, (0,0,1), 14913586496212179296111773, 1977, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0129 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0129 = true := by decide +kernel

def job068_0130 : Job table068 :=
  ⟨radial0043, some columns068_030, values068% radial0043, 0, (0,0,1), 47790684348854336237705031, 1978, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0130 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0130 = true := by decide +kernel

def job068_0131 : Job table068 :=
  ⟨Adaptive.basis0089, some columns068_030, values068% Adaptive.basis0089, 0, (0,0,1), 73619540350238361854009692, 1979, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0131 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0131 = true := by decide +kernel


end Stage7C.Sign
