import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part069_0216 : Part table069 := (475354432, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0216 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 391468352 0 part069_0216 = true := by decide +kernel

def part069_0217 : Part table069 := (559240512, 0, (0,0,1), .inr [(slice069_001_0, false), (slice069_005_0, false)])
theorem ok069_0217 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 475354432 0 part069_0217 = true := by decide +kernel

def part069_0218 : Part table069 := (894784832, 0, (0,0,1), .inr [(slice069_001_1, false), (slice069_005_1, false)])
theorem ok069_0218 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 727012672 0 part069_0218 = true := by decide +kernel

def part069_0219 : Part table069 := (1062556992, 0, (0,0,1), .inr [(slice069_001_1, false), (slice069_005_1, false)])
theorem ok069_0219 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 894784832 0 part069_0219 = true := by decide +kernel

def part069_0220 : Part table069 := (1230329152, 0, (0,0,1), .inr [(slice069_001_1, false), (slice069_005_1, false)])
theorem ok069_0220 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 1062556992 0 part069_0220 = true := by decide +kernel

def part069_0221 : Part table069 := (2236962112, 0, (0,0,1), .inr [(slice069_001_1, false), (slice069_005_1, false)])
theorem ok069_0221 : check table069 264065564184142694855179741415079936 315988532769490971140484704707280896 1901417792 0 part069_0221 = true := by decide +kernel


end Stage7C.Sign
