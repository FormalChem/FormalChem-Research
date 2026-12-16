import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0174 : Job table068 :=
  ⟨Adaptive.basis0344, some columns068_000, values068% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0174 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0174 = true := by decide +kernel

def job068_0175 : Job table068 :=
  ⟨Adaptive.basis0221, some columns068_000, values068% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0175 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0175 = true := by decide +kernel

def job068_0176 : Job table068 :=
  ⟨Adaptive.basis0345, some columns068_000, values068% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0176 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0176 = true := by decide +kernel

def job068_0177 : Job table068 :=
  ⟨Adaptive.basis0491, some columns068_000, values068% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0177 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0177 = true := by decide +kernel

def job068_0178 : Job table068 :=
  ⟨Adaptive.basis0222, some columns068_000, values068% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0178 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0178 = true := by decide +kernel

def job068_0179 : Job table068 :=
  ⟨Adaptive.basis0132, some columns068_000, values068% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0179 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0179 = true := by decide +kernel


end Stage7C.Sign
