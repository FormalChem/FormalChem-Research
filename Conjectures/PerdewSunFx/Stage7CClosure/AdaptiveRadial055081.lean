import Stage7CClosure.AdaptiveFine055011000

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part055_0243 : Part table055 := (8947848512, 8002333587883950080, (1924, 0, 1), .inr [(slice055_011_0, false)])

theorem part055_0243_ok : check table055 18080500511055235953547477818277888 21325686047639503221379038024040448 7605671232 8031989717394947771657 part055_0243 = true := by decide +kernel

end Stage7C.Adaptive
