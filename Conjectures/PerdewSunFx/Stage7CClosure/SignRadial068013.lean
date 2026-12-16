import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignColumns068003
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0078 : Job table068 :=
  ⟨Adaptive.basis0250, some columns068_014, values068% Adaptive.basis0250, 0, (0,0,1), 22171056528838184780848258, 1939, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0078 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0078 = true := by decide +kernel

def job068_0079 : Job table068 :=
  ⟨Adaptive.basis0251, some columns068_014, values068% Adaptive.basis0251, 0, (0,0,1), 42879820458597191236511245, 1939, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0079 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0079 = true := by decide +kernel

def job068_0080 : Job table068 :=
  ⟨Adaptive.basis0252, some columns068_015, values068% Adaptive.basis0252, 0, (0,0,1), 62468051392468702765406834, 1940, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0080 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0080 = true := by decide +kernel

def job068_0081 : Job table068 :=
  ⟨Adaptive.basis0253, some columns068_015, values068% Adaptive.basis0253, 0, (0,0,1), 84547194202415883469858712, 1941, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0081 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0081 = true := by decide +kernel

def job068_0082 : Job table068 :=
  ⟨Adaptive.basis0254, some columns068_015, values068% Adaptive.basis0254, 0, (0,0,1), 20961390076323560591738620, 1942, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0082 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0082 = true := by decide +kernel

def job068_0083 : Job table068 :=
  ⟨Adaptive.basis0255, some columns068_015, values068% Adaptive.basis0255, 0, (0,0,1), 105521678775266890454882706, 1942, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0083 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0083 = true := by decide +kernel


end Stage7C.Sign
