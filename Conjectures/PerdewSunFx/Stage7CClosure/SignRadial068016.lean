import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignBasis021
import Stage7CClosure.SignColumns068005
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0096 : Job table068 :=
  ⟨Adaptive.basis0268, some columns068_020, values068% Adaptive.basis0268, 0, (0,0,1), 79485552922919101315421073, 1952, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0096 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0096 = true := by decide +kernel

def job068_0097 : Job table068 :=
  ⟨Adaptive.basis0403, some columns068_020, values068% Adaptive.basis0403, 0, (0,0,1), 78520107631483238789766094, 1953, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0097 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0097 = true := by decide +kernel

def job068_0098 : Job table068 :=
  ⟨Adaptive.basis0404, some columns068_020, values068% Adaptive.basis0404, 0, (0,0,1), 73196085680519112696260327, 1953, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0098 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0098 = true := by decide +kernel

def job068_0099 : Job table068 :=
  ⟨Adaptive.basis0270, some columns068_021, values068% Adaptive.basis0270, 0, (0,0,1), 65015640365666692652888259, 1954, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0099 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0099 = true := by decide +kernel

def job068_0100 : Job table068 :=
  ⟨Adaptive.basis0271, some columns068_021, values068% Adaptive.basis0271, 0, (0,0,1), 62107031360174221523956982, 1955, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0100 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0100 = true := by decide +kernel

def job068_0101 : Job table068 :=
  ⟨radial0128, some columns068_021, values068% radial0128, 0, (0,0,1), 1297335193641382278846808, 1955, [(slice068_000_0, false), (slice068_002_0, false)]⟩
theorem ok068_0101 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0101 = true := by decide +kernel


end Stage7C.Sign
