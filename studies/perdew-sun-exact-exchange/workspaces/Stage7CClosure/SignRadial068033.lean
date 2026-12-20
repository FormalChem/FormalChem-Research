import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part068_0198 : Part table068 := (894784832, 0, (0,0,1), .inr [(slice068_000_2, false), (slice068_002_1, false)])
theorem ok068_0198 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 727012672 0 part068_0198 = true := by decide +kernel

def part068_0199 : Part table068 := (1062556992, 0, (0,0,1), .inr [(slice068_000_2, false), (slice068_002_1, false)])
theorem ok068_0199 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 894784832 0 part068_0199 = true := by decide +kernel

def part068_0200 : Part table068 := (1230329152, 0, (0,0,1), .inr [(slice068_000_2, false), (slice068_002_1, false)])
theorem ok068_0200 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 1062556992 0 part068_0200 = true := by decide +kernel


end Stage7C.Sign
