import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignColumns068006
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0108 : Job table068 :=
  ⟨radial0129, some columns068_025, values068% radial0129, 0, (0,0,1), 15066704238070729589389824, 1960, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0108 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0108 = true := by decide +kernel

def job068_0109 : Job table068 :=
  ⟨radial0130, some columns068_025, values068% radial0130, 0, (0,0,1), 15657555351685324917580062, 1962, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0109 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0109 = true := by decide +kernel

def job068_0110 : Job table068 :=
  ⟨Adaptive.basis0165, some columns068_026, values068% Adaptive.basis0165, 0, (0,0,1), 36015647493130914858532497, 1963, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0110 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0110 = true := by decide +kernel

def job068_0111 : Job table068 :=
  ⟨Adaptive.basis0166, some columns068_026, values068% Adaptive.basis0166, 0, (0,0,1), 39592494748590115522837457, 1963, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0111 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0111 = true := by decide +kernel

def job068_0112 : Job table068 :=
  ⟨Adaptive.basis0167, some columns068_026, values068% Adaptive.basis0167, 0, (0,0,1), 42967301334131267144204853, 1964, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0112 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0112 = true := by decide +kernel

def job068_0113 : Job table068 :=
  ⟨Adaptive.basis0168, some columns068_026, values068% Adaptive.basis0168, 0, (0,0,1), 46153752271320527187127190, 1965, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0113 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0113 = true := by decide +kernel


end Stage7C.Sign
