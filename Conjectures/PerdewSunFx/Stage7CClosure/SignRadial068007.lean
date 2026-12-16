import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignColumns068001
import Stage7CClosure.SignColumns068002
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068001
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0042 : Job table068 :=
  ⟨radial0066, some columns068_006, values068% radial0066, 0, (0,0,1), 593102890664096756945993497, 1913, [(slice068_001_0, true)]⟩
theorem ok068_0042 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0042 = true := by decide +kernel

def job068_0043 : Job table068 :=
  ⟨radial0048, some columns068_007, values068% radial0048, 0, (0,0,1), 310195447184764298975433187, 1915, [(slice068_000_1, true), (slice068_002_0, false)]⟩
theorem ok068_0043 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0043 = true := by decide +kernel

def job068_0044 : Job table068 :=
  ⟨radial0082, some columns068_007, values068% radial0082, 0, (0,0,1), 735626085521358219284988633, 1917, [(slice068_001_0, true)]⟩
theorem ok068_0044 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0044 = true := by decide +kernel

def job068_0045 : Job table068 :=
  ⟨radial0083, some columns068_008, values068% radial0083, 0, (0,0,1), 400619016097891500554269290, 1918, [(slice068_000_1, true), (slice068_002_0, false)]⟩
theorem ok068_0045 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0045 = true := by decide +kernel

def job068_0046 : Job table068 :=
  ⟨radial0067, some columns068_008, values068% radial0067, 0, (0,0,1), 246448537834599525622397827, 1919, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0046 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0046 = true := by decide +kernel

def job068_0047 : Job table068 :=
  ⟨radial0068, some columns068_008, values068% radial0068, 0, (0,0,1), 52640549807389816745916554, 1920, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0047 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0047 = true := by decide +kernel


end Stage7C.Sign
