import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns068002
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0060 : Job table068 :=
  ⟨Adaptive.basis0505, some columns068_010, values068% Adaptive.basis0505, 0, (0,0,1), 32751120291484676098934615, 1927, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0060 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0060 = true := by decide +kernel

def job068_0061 : Job table068 :=
  ⟨Adaptive.basis0506, some columns068_010, values068% Adaptive.basis0506, 0, (0,0,1), 30602088366760577451708999, 1928, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0061 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0061 = true := by decide +kernel

def job068_0062 : Job table068 :=
  ⟨Adaptive.basis0507, some columns068_011, values068% Adaptive.basis0507, 0, (0,0,1), 7424836997761444770102347, 1928, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0062 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0062 = true := by decide +kernel

def job068_0063 : Job table068 :=
  ⟨Adaptive.basis0508, some columns068_011, values068% Adaptive.basis0508, 0, (0,0,1), 12549723188128951699629787, 1929, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0063 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0063 = true := by decide +kernel

def job068_0064 : Job table068 :=
  ⟨Adaptive.basis0369, some columns068_011, values068% Adaptive.basis0369, 0, (0,0,1), 16979507083955782890229969, 1929, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0064 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0064 = true := by decide +kernel

def job068_0065 : Job table068 :=
  ⟨Adaptive.basis0370, some columns068_011, values068% Adaptive.basis0370, 0, (0,0,1), 21067544525797025160837202, 1929, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0065 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0065 = true := by decide +kernel


end Stage7C.Sign
