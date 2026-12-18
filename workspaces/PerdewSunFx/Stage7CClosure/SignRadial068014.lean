import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.SignColumns068004
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0084 : Job table068 :=
  ⟨Adaptive.basis0256, some columns068_016, values068% Adaptive.basis0256, 0, (0,0,1), 106933536634333587885967454, 1943, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0084 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0084 = true := by decide +kernel

def job068_0085 : Job table068 :=
  ⟨Adaptive.basis0257, some columns068_016, values068% Adaptive.basis0257, 0, (0,0,1), 22366043500458205454520630, 1944, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0085 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0085 = true := by decide +kernel

def job068_0086 : Job table068 :=
  ⟨Adaptive.basis0258, some columns068_016, values068% Adaptive.basis0258, 0, (0,0,1), 23440885365301888971677158, 1945, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0086 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0086 = true := by decide +kernel

def job068_0087 : Job table068 :=
  ⟨Adaptive.basis0259, some columns068_016, values068% Adaptive.basis0259, 0, (0,0,1), 24291363951655040889681333, 1946, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0087 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0087 = true := by decide +kernel

def job068_0088 : Job table068 :=
  ⟨Adaptive.basis0260, some columns068_017, values068% Adaptive.basis0260, 0, (0,0,1), 22879610378865047219523014, 1946, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0088 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0088 = true := by decide +kernel

def job068_0089 : Job table068 :=
  ⟨Adaptive.basis0261, some columns068_017, values068% Adaptive.basis0261, 0, (0,0,1), 32161242539255990449023234, 1947, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0089 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0089 = true := by decide +kernel


end Stage7C.Sign
