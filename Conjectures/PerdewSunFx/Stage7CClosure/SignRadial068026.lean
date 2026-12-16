import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis023
import Stage7CClosure.SignColumns068011
import Stage7CClosure.SignColumns068012
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0156 : Job table068 :=
  ⟨radial0138, some columns068_044, values068% radial0138, 0, (0,0,1), 42091314601921931339522502, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0156 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0156 = true := by decide +kernel

def job068_0157 : Job table068 :=
  ⟨radial0100, some columns068_044, values068% radial0100, 0, (0,0,1), 26821898385735616664331878, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0157 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0157 = true := by decide +kernel

def job068_0158 : Job table068 :=
  ⟨radial0038, some columns068_045, values068% radial0038, 0, (0,0,1), 10206842211569128685594214, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0158 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0158 = true := by decide +kernel

def job068_0159 : Job table068 :=
  ⟨Adaptive.basis0553, some columns068_046, values068% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0159 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0159 = true := by decide +kernel

def job068_0160 : Job table068 :=
  ⟨Adaptive.basis0554, some columns068_047, values068% Adaptive.basis0554, 0, (0,0,1), 1340430736580263556765013, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0160 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0160 = true := by decide +kernel

def job068_0161 : Job table068 :=
  ⟨radial0076, some columns068_048, values068% radial0076, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0161 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0161 = true := by decide +kernel


end Stage7C.Sign
