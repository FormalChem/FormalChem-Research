import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part063_0156 : Part table063 := (2236962112, 0, (0,0,1), .inr [(slice063_001_0, false)])
theorem ok063_0156 : check table063 82335174135423727856612369892376576 95315916281760796927938610715426816 1901417792 0 part063_0156 = true := by decide +kernel

def part063_0157 : Part table063 := (4250228032, 0, (0,0,1), .inr [(slice063_001_0, false)])
theorem ok063_0157 : check table063 82335174135423727856612369892376576 95315916281760796927938610715426816 3579139392 0 part063_0157 = true := by decide +kernel

def part063_0158 : Part table063 := (4921316672, 0, (0,0,1), .inr [(slice063_001_0, false)])
theorem ok063_0158 : check table063 82335174135423727856612369892376576 95315916281760796927938610715426816 4250228032 0 part063_0158 = true := by decide +kernel


end Stage7C.Sign
