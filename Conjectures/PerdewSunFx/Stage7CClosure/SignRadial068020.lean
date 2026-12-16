import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignBasis022
import Stage7CClosure.SignColumns068007
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0120 : Job table068 :=
  ⟨radial0131, some columns068_028, values068% radial0131, 0, (0,0,1), 29003260529183892576722659, 1969, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0120 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0120 = true := by decide +kernel

def job068_0121 : Job table068 :=
  ⟨radial0132, some columns068_028, values068% radial0132, 0, (0,0,1), 26005630251535514815096372, 1970, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0121 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0121 = true := by decide +kernel

def job068_0122 : Job table068 :=
  ⟨radial0133, some columns068_028, values068% radial0133, 0, (0,0,1), 23938513700001506337333479, 1971, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0122 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0122 = true := by decide +kernel

def job068_0123 : Job table068 :=
  ⟨Adaptive.basis0075, some columns068_029, values068% Adaptive.basis0075, 0, (0,0,1), 84928131790795076741630805, 1972, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0123 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0123 = true := by decide +kernel

def job068_0124 : Job table068 :=
  ⟨Adaptive.basis0076, some columns068_029, values068% Adaptive.basis0076, 0, (0,0,1), 90030040648453352609688024, 1972, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0124 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0124 = true := by decide +kernel

def job068_0125 : Job table068 :=
  ⟨radial0134, some columns068_029, values068% radial0134, 0, (0,0,1), 10765709807871380375819697, 1973, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0125 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0125 = true := by decide +kernel


end Stage7C.Sign
