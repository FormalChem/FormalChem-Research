import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.AdaptiveBasis088
import Stage7CClosure.SignColumns069005
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0114 : Job table069 :=
  ⟨Adaptive.basis0271, some columns069_021, values069% Adaptive.basis0271, 0, (0,0,1), 3896589199044564614901198, 1955, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0114 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0114 = true := by decide +kernel

def job069_0115 : Job table069 :=
  ⟨Adaptive.basis0406, some columns069_021, values069% Adaptive.basis0406, 0, (0,0,1), 84271689885509757059940690, 1955, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0115 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0115 = true := by decide +kernel

def job069_0116 : Job table069 :=
  ⟨Adaptive.basis0531, some columns069_022, values069% Adaptive.basis0531, 0, (0,0,1), 82775336909286238223007286, 1956, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0116 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0116 = true := by decide +kernel

def job069_0117 : Job table069 :=
  ⟨Adaptive.basis0532, some columns069_022, values069% Adaptive.basis0532, 0, (0,0,1), 83937154809142904117020737, 1957, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0117 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0117 = true := by decide +kernel

def job069_0118 : Job table069 :=
  ⟨Adaptive.basis0274, some columns069_023, values069% Adaptive.basis0274, 0, (0,0,1), 29433405652430507413377312, 1957, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0118 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0118 = true := by decide +kernel

def job069_0119 : Job table069 :=
  ⟨Adaptive.basis0275, some columns069_023, values069% Adaptive.basis0275, 0, (0,0,1), 40943921110408677564841680, 1958, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0119 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0119 = true := by decide +kernel


end Stage7C.Sign
