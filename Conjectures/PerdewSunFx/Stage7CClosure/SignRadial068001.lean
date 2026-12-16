import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0006 : Job table068 :=
  ⟨Adaptive.basis0004, some columns068_000, values068% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice068_001_0, false)]⟩
theorem ok068_0006 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0006 = true := by decide +kernel

def job068_0007 : Job table068 :=
  ⟨Adaptive.basis0005, some columns068_000, values068% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice068_001_0, true)]⟩
theorem ok068_0007 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0007 = true := by decide +kernel

def job068_0008 : Job table068 :=
  ⟨Adaptive.basis0006, some columns068_000, values068% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice068_001_0, true)]⟩
theorem ok068_0008 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0008 = true := by decide +kernel

def job068_0009 : Job table068 :=
  ⟨Adaptive.basis0007, some columns068_000, values068% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice068_001_0, false)]⟩
theorem ok068_0009 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0009 = true := by decide +kernel

def job068_0010 : Job table068 :=
  ⟨Adaptive.basis0008, some columns068_000, values068% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice068_001_0, true)]⟩
theorem ok068_0010 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0010 = true := by decide +kernel

def job068_0011 : Job table068 :=
  ⟨radial0020, some columns068_000, values068% radial0020, 0, (0,0,1), 399076854419989291047024097575777, 929, [(slice068_001_0, true)]⟩
theorem ok068_0011 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0011 = true := by decide +kernel


end Stage7C.Sign
