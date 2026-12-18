import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.SignColumns069000
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0210 : Job table069 :=
  ⟨Adaptive.basis0139, some columns069_000, values069% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0210 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0210 = true := by decide +kernel

def job069_0211 : Job table069 :=
  ⟨Adaptive.basis0026, some columns069_000, values069% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0211 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0211 = true := by decide +kernel

def part069_0212 : Part table069 := (139810112, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0212 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 134217728 0 part069_0212 = true := by decide +kernel

def part069_0213 : Part table069 := (223696192, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0213 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 181753152 0 part069_0213 = true := by decide +kernel

def part069_0214 : Part table069 := (265639232, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0214 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 223696192 0 part069_0214 = true := by decide +kernel

def part069_0215 : Part table069 := (307582272, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0215 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 265639232 0 part069_0215 = true := by decide +kernel


end Stage7C.Sign
