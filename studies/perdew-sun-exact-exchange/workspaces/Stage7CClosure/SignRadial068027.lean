import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns068012
import Stage7CClosure.SignColumns068013
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0162 : Job table068 :=
  ⟨radial0039, some columns068_048, values068% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0162 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0162 = true := by decide +kernel

def job068_0163 : Job table068 :=
  ⟨Adaptive.basis0624, some columns068_049, values068% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0163 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0163 = true := by decide +kernel

def job068_0164 : Job table068 :=
  ⟨Adaptive.basis0625, some columns068_050, values068% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0164 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0164 = true := by decide +kernel

def job068_0165 : Job table068 :=
  ⟨Adaptive.basis0121, some columns068_051, values068% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0165 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0165 = true := by decide +kernel

def job068_0166 : Job table068 :=
  ⟨Adaptive.basis0486, some columns068_052, values068% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0166 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0166 = true := by decide +kernel

def job068_0167 : Job table068 :=
  ⟨Adaptive.basis0559, some columns068_053, values068% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0167 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0167 = true := by decide +kernel


end Stage7C.Sign
