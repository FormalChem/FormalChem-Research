import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part070_0270 : Part table070 := (1230329152, 0, (0,0,1), .inr [(slice070_001_1, false), (slice070_006_1, false)])
theorem ok070_0270 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 1062556992 0 part070_0270 = true := by decide +kernel

def part070_0271 : Part table070 := (2236962112, 0, (0,0,1), .inr [(slice070_001_1, false), (slice070_006_1, false)])
theorem ok070_0271 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 1901417792 0 part070_0271 = true := by decide +kernel


end Stage7C.Sign
