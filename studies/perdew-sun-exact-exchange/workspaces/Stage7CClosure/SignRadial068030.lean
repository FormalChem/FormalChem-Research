import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0180 : Job table068 :=
  ⟨Adaptive.basis0133, some columns068_000, values068% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0180 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0180 = true := by decide +kernel

def job068_0181 : Job table068 :=
  ⟨Adaptive.basis0346, some columns068_000, values068% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0181 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0181 = true := by decide +kernel

def job068_0182 : Job table068 :=
  ⟨Adaptive.basis0134, some columns068_000, values068% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0182 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0182 = true := by decide +kernel

def job068_0183 : Job table068 :=
  ⟨Adaptive.basis0135, some columns068_000, values068% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0183 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0183 = true := by decide +kernel

def job068_0184 : Job table068 :=
  ⟨Adaptive.basis0492, some columns068_000, values068% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0184 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0184 = true := by decide +kernel

def job068_0185 : Job table068 :=
  ⟨Adaptive.basis0136, some columns068_000, values068% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0185 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0185 = true := by decide +kernel


end Stage7C.Sign
