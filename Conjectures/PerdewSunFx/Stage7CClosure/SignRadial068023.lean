import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns068007
import Stage7CClosure.SignColumns068008
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0138 : Job table068 :=
  ⟨Adaptive.basis0610, some columns068_031, values068% Adaptive.basis0610, 0, (0,0,1), 117623655286764569388791318, 1985, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0138 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0138 = true := by decide +kernel

def job068_0139 : Job table068 :=
  ⟨Adaptive.basis0611, some columns068_032, values068% Adaptive.basis0611, 0, (0,0,1), 103811217293676492110249778, 1986, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0139 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0139 = true := by decide +kernel

def job068_0140 : Job table068 :=
  ⟨Adaptive.basis0612, some columns068_032, values068% Adaptive.basis0612, 0, (0,0,1), 26060063828928377757087000, 1987, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0140 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0140 = true := by decide +kernel

def job068_0141 : Job table068 :=
  ⟨Adaptive.basis0613, some columns068_033, values068% Adaptive.basis0613, 0, (0,0,1), 41896851388164001306008868, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0141 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0141 = true := by decide +kernel

def job068_0142 : Job table068 :=
  ⟨radial0118, some columns068_033, values068% radial0118, 0, (0,0,1), 59190893458275372593597970, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0142 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0142 = true := by decide +kernel

def job068_0143 : Job table068 :=
  ⟨radial0119, some columns068_034, values068% radial0119, 0, (0,0,1), 66250409466988539610107002, 1988, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0143 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0143 = true := by decide +kernel


end Stage7C.Sign
