import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignColumns068004
import Stage7CClosure.SignColumns068005
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0090 : Job table068 :=
  ⟨Adaptive.basis0262, some columns068_018, values068% Adaptive.basis0262, 0, (0,0,1), 15821183558689564798857408, 1948, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0090 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0090 = true := by decide +kernel

def job068_0091 : Job table068 :=
  ⟨Adaptive.basis0263, some columns068_018, values068% Adaptive.basis0263, 0, (0,0,1), 27294463916215574940509509, 1948, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0091 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0091 = true := by decide +kernel

def job068_0092 : Job table068 :=
  ⟨Adaptive.basis0264, some columns068_019, values068% Adaptive.basis0264, 0, (0,0,1), 35724035762046239174418954, 1949, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0092 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0092 = true := by decide +kernel

def job068_0093 : Job table068 :=
  ⟨Adaptive.basis0265, some columns068_019, values068% Adaptive.basis0265, 0, (0,0,1), 51462643455563517411170124, 1950, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0093 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0093 = true := by decide +kernel

def job068_0094 : Job table068 :=
  ⟨Adaptive.basis0266, some columns068_019, values068% Adaptive.basis0266, 0, (0,0,1), 63975176613143880446213665, 1951, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0094 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0094 = true := by decide +kernel

def job068_0095 : Job table068 :=
  ⟨Adaptive.basis0267, some columns068_020, values068% Adaptive.basis0267, 0, (0,0,1), 70263907397164697187282396, 1951, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0095 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0095 = true := by decide +kernel


end Stage7C.Sign
