import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns068002
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0048 : Job table068 :=
  ⟨radial0084, some columns068_008, values068% radial0084, 0, (0,0,1), 94100459689391056289463201, 1921, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0048 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0048 = true := by decide +kernel

def job068_0049 : Job table068 :=
  ⟨radial0085, some columns068_008, values068% radial0085, 0, (0,0,1), 42253787279377028575096647, 1922, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0049 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0049 = true := by decide +kernel

def job068_0050 : Job table068 :=
  ⟨radial0069, some columns068_008, values068% radial0069, 0, (0,0,1), 49998924209168196520262281, 1922, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0050 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0050 = true := by decide +kernel

def job068_0051 : Job table068 :=
  ⟨radial0070, some columns068_008, values068% radial0070, 0, (0,0,1), 57778878346526816751246249, 1923, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0051 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0051 = true := by decide +kernel

def job068_0052 : Job table068 :=
  ⟨Adaptive.basis0228, some columns068_009, values068% Adaptive.basis0228, 0, (0,0,1), 28087252444746977248882667, 1923, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0052 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0052 = true := by decide +kernel

def job068_0053 : Job table068 :=
  ⟨Adaptive.basis0229, some columns068_009, values068% Adaptive.basis0229, 0, (0,0,1), 45466964761929431197008459, 1924, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0053 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0053 = true := by decide +kernel


end Stage7C.Sign
