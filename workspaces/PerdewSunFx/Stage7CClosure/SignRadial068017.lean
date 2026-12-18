import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.SignColumns068005
import Stage7CClosure.SignColumns068006
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0102 : Job table068 :=
  ⟨Adaptive.basis0155, some columns068_022, values068% Adaptive.basis0155, 0, (0,0,1), 47422727155767972385370760, 1957, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0102 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0102 = true := by decide +kernel

def job068_0103 : Job table068 :=
  ⟨Adaptive.basis0156, some columns068_023, values068% Adaptive.basis0156, 0, (0,0,1), 19711579959496252569520988, 1957, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0103 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0103 = true := by decide +kernel

def job068_0104 : Job table068 :=
  ⟨Adaptive.basis0157, some columns068_023, values068% Adaptive.basis0157, 0, (0,0,1), 23152165455517430335170033, 1958, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0104 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0104 = true := by decide +kernel

def job068_0105 : Job table068 :=
  ⟨Adaptive.basis0158, some columns068_024, values068% Adaptive.basis0158, 0, (0,0,1), 25692893071955441435936604, 1959, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0105 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0105 = true := by decide +kernel

def job068_0106 : Job table068 :=
  ⟨Adaptive.basis0159, some columns068_024, values068% Adaptive.basis0159, 0, (0,0,1), 29956722186067886609767378, 1959, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0106 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0106 = true := by decide +kernel

def job068_0107 : Job table068 :=
  ⟨Adaptive.basis0160, some columns068_024, values068% Adaptive.basis0160, 0, (0,0,1), 33879986265877554342787684, 1960, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0107 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0107 = true := by decide +kernel


end Stage7C.Sign
