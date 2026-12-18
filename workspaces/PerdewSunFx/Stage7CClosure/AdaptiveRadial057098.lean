import Stage7CClosure.AdaptiveWindows057003
import Stage7CClosure.AdaptiveWindows057013
import Stage7CClosure.AdaptiveWindows057017

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part057_0294 : Part table057 := (1062556992, 350033004748039325220864, (1141, 0, 1), .inr [(slice057_003_4, false), (slice057_013_4, false), (slice057_017_4, false)])

theorem part057_0294_ok : check table057 26517982906174330849909534353260544 33008353979342865385572654764785664 894784832 2978250583102859561276 part057_0294 = true := by decide +kernel

def part057_0295 : Part table057 := (1230329152, 28805966405921381071417, (1216, -418955551497733752263, 99503421231331611640856576), .inr [(slice057_003_4, false), (slice057_013_4, false), (slice057_017_4, false)])

theorem part057_0295_ok : check table057 26517982906174330849909534353260544 33008353979342865385572654764785664 1062556992 3537014097917290268688 part057_0295 = true := by decide +kernel

end Stage7C.Adaptive
