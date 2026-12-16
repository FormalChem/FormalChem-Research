import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns068001
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068001
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0036 : Job table068 :=
  ⟨radial0115, some columns068_004, values068% radial0115, 0, (0,0,1), 3635843469839022647455418593, 1899, [(slice068_001_0, true)]⟩
theorem ok068_0036 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0036 = true := by decide +kernel

def job068_0037 : Job table068 :=
  ⟨radial0078, some columns068_004, values068% radial0078, 0, (0,0,1), 909185433855009750423997737, 1900, [(slice068_000_1, false), (slice068_002_2, false)]⟩
theorem ok068_0037 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0037 = true := by decide +kernel

def job068_0038 : Job table068 :=
  ⟨radial0079, some columns068_005, values068% radial0079, 0, (0,0,1), 923635947790290324336755232, 1903, [(slice068_001_0, false)]⟩
theorem ok068_0038 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0038 = true := by decide +kernel

def job068_0039 : Job table068 :=
  ⟨radial0080, some columns068_005, values068% radial0080, 0, (0,0,1), 1321384523077533312773687197, 1906, [(slice068_001_0, false)]⟩
theorem ok068_0039 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0039 = true := by decide +kernel

def job068_0040 : Job table068 :=
  ⟨radial0081, some columns068_005, values068% radial0081, 0, (0,0,1), 1241884422608512553098818091, 1908, [(slice068_001_0, false)]⟩
theorem ok068_0040 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0040 = true := by decide +kernel

def job068_0041 : Job table068 :=
  ⟨radial0065, some columns068_006, values068% radial0065, 0, (0,0,1), 393945808559023117789951706, 1910, [(slice068_001_0, true)]⟩
theorem ok068_0041 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0041 = true := by decide +kernel


end Stage7C.Sign
