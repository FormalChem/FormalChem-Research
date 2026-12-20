import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis020
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0012 : Job table068 :=
  ⟨Adaptive.basis0009, some columns068_000, values068% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice068_001_0, true)]⟩
theorem ok068_0012 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0012 = true := by decide +kernel

def job068_0013 : Job table068 :=
  ⟨radial0059, some columns068_001, values068% radial0059, 0, (0,0,1), 191207421931412540359389021515, 1409, [(slice068_001_0, true)]⟩
theorem ok068_0013 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0013 = true := by decide +kernel

def job068_0014 : Job table068 :=
  ⟨radial0120, some columns068_001, values068% radial0120, 0, (0,0,1), 104188836950175381013793071765, 1435, [(slice068_001_0, true)]⟩
theorem ok068_0014 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0014 = true := by decide +kernel

def job068_0015 : Job table068 :=
  ⟨Adaptive.basis0495, some columns068_001, values068% Adaptive.basis0495, 0, (0,0,1), 222292344774992760196005023823, 1445, [(slice068_001_0, true)]⟩
theorem ok068_0015 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0015 = true := by decide +kernel

def job068_0016 : Job table068 :=
  ⟨radial0060, some columns068_001, values068% radial0060, 0, (0,0,1), 153037176378036587048243485541, 1461, [(slice068_001_0, true)]⟩
theorem ok068_0016 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0016 = true := by decide +kernel

def job068_0017 : Job table068 :=
  ⟨radial0061, some columns068_001, values068% radial0061, 0, (0,0,1), 209671675485094240800011093967, 1477, [(slice068_001_0, true)]⟩
theorem ok068_0017 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0017 = true := by decide +kernel


end Stage7C.Sign
