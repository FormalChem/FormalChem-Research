import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.AdaptiveBasis085
import Stage7CClosure.SignColumns069003
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0084 : Job table069 :=
  ⟨Adaptive.basis0248, some columns069_014, values069% Adaptive.basis0248, 0, (0,0,1), 69629985115826174102971262, 1936, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0084 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0084 = true := by decide +kernel

def job069_0085 : Job table069 :=
  ⟨Adaptive.basis0380, some columns069_014, values069% Adaptive.basis0380, 0, (0,0,1), 77681634007397566463983223, 1937, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0085 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0085 = true := by decide +kernel

def job069_0086 : Job table069 :=
  ⟨Adaptive.basis0381, some columns069_014, values069% Adaptive.basis0381, 0, (0,0,1), 85167448307364058121929925, 1937, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0086 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0086 = true := by decide +kernel

def job069_0087 : Job table069 :=
  ⟨Adaptive.basis0511, some columns069_014, values069% Adaptive.basis0511, 0, (0,0,1), 92118630049211886028120492, 1938, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0087 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0087 = true := by decide +kernel

def job069_0088 : Job table069 :=
  ⟨Adaptive.basis0512, some columns069_014, values069% Adaptive.basis0512, 0, (0,0,1), 98053330202097820657253552, 1938, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0088 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0088 = true := by decide +kernel

def job069_0089 : Job table069 :=
  ⟨Adaptive.basis0250, some columns069_014, values069% Adaptive.basis0250, 0, (0,0,1), 10398675471333129308435740, 1939, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0089 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0089 = true := by decide +kernel


end Stage7C.Sign
