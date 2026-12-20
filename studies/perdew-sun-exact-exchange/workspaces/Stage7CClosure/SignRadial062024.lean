import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part062_0144 : Part table062 := (4250228032, 0, (0,0,1), .inr [(slice062_000_0, false)])
theorem ok062_0144 : check table062 69354431989086658785286129069326336 82335174135423727856612369892376576 3579139392 0 part062_0144 = true := by decide +kernel

def part062_0145 : Part table062 := (4921316672, 0, (0,0,1), .inr [(slice062_000_0, false)])
theorem ok062_0145 : check table062 69354431989086658785286129069326336 82335174135423727856612369892376576 4250228032 0 part062_0145 = true := by decide +kernel


end Stage7C.Sign
