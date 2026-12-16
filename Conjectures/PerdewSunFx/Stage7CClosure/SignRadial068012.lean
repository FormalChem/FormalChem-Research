import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.SignBasis015
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns068003
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068001
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0072 : Job table068 :=
  ⟨radial0090, some columns068_013, values068% radial0090, 0, (0,0,1), 19440684772543646910179860, 1934, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0072 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0072 = true := by decide +kernel

def job068_0073 : Job table068 :=
  ⟨radial0091, some columns068_013, values068% radial0091, 0, (0,0,1), 20118567800687858504166341, 1935, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0073 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0073 = true := by decide +kernel

def job068_0074 : Job table068 :=
  ⟨Adaptive.basis0247, some columns068_013, values068% Adaptive.basis0247, 0, (0,0,1), 68619066128790986210990812, 1936, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0074 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0074 = true := by decide +kernel

def job068_0075 : Job table068 :=
  ⟨Adaptive.basis0248, some columns068_014, values068% Adaptive.basis0248, 0, (0,0,1), 70563646669775046310877134, 1936, [(slice068_001_0, false)]⟩
theorem ok068_0075 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0075 = true := by decide +kernel

def job068_0076 : Job table068 :=
  ⟨radial0116, some columns068_014, values068% radial0116, 0, (0,0,1), 11667375261005632461915810, 1937, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0076 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0076 = true := by decide +kernel

def job068_0077 : Job table068 :=
  ⟨radial0117, some columns068_014, values068% radial0117, 0, (0,0,1), 20079929652076500795948569, 1938, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0077 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0077 = true := by decide +kernel


end Stage7C.Sign
