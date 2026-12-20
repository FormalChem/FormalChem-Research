import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part064_0198 : Part table064 := (1062556992, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0198 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 894784832 0 part064_0198 = true := by decide +kernel

def part064_0199 : Part table064 := (1230329152, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0199 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 1062556992 0 part064_0199 = true := by decide +kernel

def part064_0200 : Part table064 := (1901417792, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0200 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 1565873472 0 part064_0200 = true := by decide +kernel

def part064_0201 : Part table064 := (2236962112, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0201 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 1901417792 0 part064_0201 = true := by decide +kernel


end Stage7C.Sign
