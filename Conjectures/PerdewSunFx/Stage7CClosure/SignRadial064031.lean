import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0186 : Job table064 :=
  ⟨Adaptive.basis0347, some columns064_000, values064% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice064_001_0, false)]⟩
theorem ok064_0186 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0186 = true := by decide +kernel

def job064_0187 : Job table064 :=
  ⟨Adaptive.basis0139, some columns064_000, values064% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice064_001_0, false)]⟩
theorem ok064_0187 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0187 = true := by decide +kernel

def job064_0188 : Job table064 :=
  ⟨Adaptive.basis0026, some columns064_000, values064% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice064_001_0, false)]⟩
theorem ok064_0188 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0188 = true := by decide +kernel

def part064_0189 : Part table064 := (139810112, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0189 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 134217728 0 part064_0189 = true := by decide +kernel

def part064_0190 : Part table064 := (181753152, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0190 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 139810112 0 part064_0190 = true := by decide +kernel

def part064_0191 : Part table064 := (223696192, 0, (0,0,1), .inr [(slice064_001_0, false)])
theorem ok064_0191 : check table064 95315916281760796927938610715426816 118681252145167521256325844196917248 181753152 0 part064_0191 = true := by decide +kernel


end Stage7C.Sign
