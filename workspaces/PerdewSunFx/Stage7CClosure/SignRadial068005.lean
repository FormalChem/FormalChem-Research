import Stage7CClosure.SignBasis017
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignColumns068001
import Stage7CClosure.SignWindows068001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0030 : Job table068 :=
  ⟨radial0111, some columns068_003, values068% radial0111, 0, (0,0,1), 7925118600003926531612030893, 1891, [(slice068_001_0, true)]⟩
theorem ok068_0030 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0030 = true := by decide +kernel

def job068_0031 : Job table068 :=
  ⟨radial0103, some columns068_003, values068% radial0103, 0, (0,0,1), 4414336361863395305600149514, 1892, [(slice068_001_0, true)]⟩
theorem ok068_0031 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0031 = true := by decide +kernel

def job068_0032 : Job table068 :=
  ⟨radial0104, some columns068_004, values068% radial0104, 0, (0,0,1), 3892531848443066635664266831, 1893, [(slice068_001_0, true)]⟩
theorem ok068_0032 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0032 = true := by decide +kernel

def job068_0033 : Job table068 :=
  ⟨radial0112, some columns068_004, values068% radial0112, 0, (0,0,1), 4014336161054561034600773409, 1895, [(slice068_001_0, true)]⟩
theorem ok068_0033 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0033 = true := by decide +kernel

def job068_0034 : Job table068 :=
  ⟨radial0113, some columns068_004, values068% radial0113, 0, (0,0,1), 3981484984873596169947698442, 1896, [(slice068_001_0, true)]⟩
theorem ok068_0034 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0034 = true := by decide +kernel

def job068_0035 : Job table068 :=
  ⟨radial0114, some columns068_004, values068% radial0114, 0, (0,0,1), 3847642987981977924822556950, 1898, [(slice068_001_0, true)]⟩
theorem ok068_0035 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0035 = true := by decide +kernel


end Stage7C.Sign
