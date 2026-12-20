import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part068_0192 : Part table068 := (181753152, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0192 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 139810112 0 part068_0192 = true := by decide +kernel

def part068_0193 : Part table068 := (223696192, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0193 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 181753152 0 part068_0193 = true := by decide +kernel

def part068_0194 : Part table068 := (265639232, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0194 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 223696192 0 part068_0194 = true := by decide +kernel

def part068_0195 : Part table068 := (307582272, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0195 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 265639232 0 part068_0195 = true := by decide +kernel

def part068_0196 : Part table068 := (475354432, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0196 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 391468352 0 part068_0196 = true := by decide +kernel

def part068_0197 : Part table068 := (559240512, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_0, false)])
theorem ok068_0197 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 475354432 0 part068_0197 = true := by decide +kernel


end Stage7C.Sign
