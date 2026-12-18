import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070006
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part070_0264 : Part table070 := (265639232, 0, (0,0,1), .inr [(slice070_001_0, false), (slice070_006_0, false)])
theorem ok070_0264 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 223696192 0 part070_0264 = true := by decide +kernel

def part070_0265 : Part table070 := (307582272, 0, (0,0,1), .inr [(slice070_001_0, false), (slice070_006_0, false)])
theorem ok070_0265 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 265639232 0 part070_0265 = true := by decide +kernel

def part070_0266 : Part table070 := (475354432, 0, (0,0,1), .inr [(slice070_001_0, false), (slice070_006_0, false)])
theorem ok070_0266 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 391468352 0 part070_0266 = true := by decide +kernel

def part070_0267 : Part table070 := (559240512, 0, (0,0,1), .inr [(slice070_001_0, false), (slice070_006_1, false)])
theorem ok070_0267 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 475354432 0 part070_0267 = true := by decide +kernel

def part070_0268 : Part table070 := (894784832, 0, (0,0,1), .inr [(slice070_001_1, false), (slice070_005_1, false), (slice070_010_1, false)])
theorem ok070_0268 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 727012672 0 part070_0268 = true := by decide +kernel

def part070_0269 : Part table070 := (1062556992, 0, (0,0,1), .inr [(slice070_001_1, false), (slice070_005_1, false), (slice070_010_1, false)])
theorem ok070_0269 : check table070 315988532769490971140484704707280896 367911501354839247425789667999481856 894784832 0 part070_0269 = true := by decide +kernel


end Stage7C.Sign
