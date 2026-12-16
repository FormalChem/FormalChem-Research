import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignColumns069012
import Stage7CClosure.SignColumns069013
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0186 : Job table069 :=
  ⟨Adaptive.basis0121, some columns069_050, values069% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0186 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0186 = true := by decide +kernel

def job069_0187 : Job table069 :=
  ⟨Adaptive.basis0486, some columns069_051, values069% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0187 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0187 = true := by decide +kernel

def job069_0188 : Job table069 :=
  ⟨Adaptive.basis0559, some columns069_052, values069% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0188 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0188 = true := by decide +kernel

def job069_0189 : Job table069 :=
  ⟨Adaptive.basis0342, some columns069_053, values069% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0189 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0189 = true := by decide +kernel

def job069_0190 : Job table069 :=
  ⟨Adaptive.basis0487, some columns069_054, values069% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0190 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0190 = true := by decide +kernel

def job069_0191 : Job table069 :=
  ⟨radial0101, some columns069_000, values069% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0191 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0191 = true := by decide +kernel


end Stage7C.Sign
