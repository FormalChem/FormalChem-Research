import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns068002
import Stage7CClosure.SignColumns068003
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0066 : Job table068 :=
  ⟨radial0086, some columns068_011, values068% radial0086, 0, (0,0,1), 17560657249654873011358375, 1930, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0066 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0066 = true := by decide +kernel

def job068_0067 : Job table068 :=
  ⟨radial0087, some columns068_011, values068% radial0087, 0, (0,0,1), 27158053019784500000616908, 1931, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0067 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0067 = true := by decide +kernel

def job068_0068 : Job table068 :=
  ⟨radial0088, some columns068_011, values068% radial0088, 0, (0,0,1), 25443837634219104727601867, 1932, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0068 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0068 = true := by decide +kernel

def job068_0069 : Job table068 :=
  ⟨Adaptive.basis0377, some columns068_012, values068% Adaptive.basis0377, 0, (0,0,1), 25647420232600208880391580, 1933, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0069 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0069 = true := by decide +kernel

def job068_0070 : Job table068 :=
  ⟨Adaptive.basis0378, some columns068_012, values068% Adaptive.basis0378, 0, (0,0,1), 31921063605082376568618679, 1933, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0070 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0070 = true := by decide +kernel

def job068_0071 : Job table068 :=
  ⟨Adaptive.basis0379, some columns068_012, values068% Adaptive.basis0379, 0, (0,0,1), 13549506055019001468390425, 1933, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0071 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0071 = true := by decide +kernel


end Stage7C.Sign
