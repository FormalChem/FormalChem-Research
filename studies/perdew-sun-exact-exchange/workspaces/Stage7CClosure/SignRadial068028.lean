import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignColumns068013
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0168 : Job table068 :=
  ⟨Adaptive.basis0342, some columns068_054, values068% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0168 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0168 = true := by decide +kernel

def job068_0169 : Job table068 :=
  ⟨Adaptive.basis0487, some columns068_055, values068% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0169 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0169 = true := by decide +kernel

def job068_0170 : Job table068 :=
  ⟨radial0101, some columns068_000, values068% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0170 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0170 = true := by decide +kernel

def job068_0171 : Job table068 :=
  ⟨radial0102, some columns068_000, values068% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0171 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0171 = true := by decide +kernel

def job068_0172 : Job table068 :=
  ⟨Adaptive.basis0128, some columns068_000, values068% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0172 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0172 = true := by decide +kernel

def job068_0173 : Job table068 :=
  ⟨Adaptive.basis0129, some columns068_000, values068% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0173 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0173 = true := by decide +kernel


end Stage7C.Sign
