import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns068006
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0114 : Job table068 :=
  ⟨Adaptive.basis0169, some columns068_027, values068% Adaptive.basis0169, 0, (0,0,1), 32185345206107971877822028, 1965, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0114 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0114 = true := by decide +kernel

def job068_0115 : Job table068 :=
  ⟨Adaptive.basis0170, some columns068_027, values068% Adaptive.basis0170, 0, (0,0,1), 92562788112992840629724404, 1966, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0115 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0115 = true := by decide +kernel

def job068_0116 : Job table068 :=
  ⟨Adaptive.basis0171, some columns068_027, values068% Adaptive.basis0171, 0, (0,0,1), 47366412861963497610491345, 1966, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0116 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0116 = true := by decide +kernel

def job068_0117 : Job table068 :=
  ⟨Adaptive.basis0172, some columns068_027, values068% Adaptive.basis0172, 0, (0,0,1), 53699839856231527607040274, 1967, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0117 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0117 = true := by decide +kernel

def job068_0118 : Job table068 :=
  ⟨Adaptive.basis0276, some columns068_027, values068% Adaptive.basis0276, 0, (0,0,1), 59225721555725311144041284, 1967, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0118 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0118 = true := by decide +kernel

def job068_0119 : Job table068 :=
  ⟨Adaptive.basis0277, some columns068_027, values068% Adaptive.basis0277, 0, (0,0,1), 63864920184707857889632261, 1968, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0119 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0119 = true := by decide +kernel


end Stage7C.Sign
