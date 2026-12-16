import Stage7CClosure.AdaptiveBasis011
import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns064006
import Stage7CClosure.SignColumns064007
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0108 : Job table064 :=
  ⟨Adaptive.basis0277, some columns064_027, values064% Adaptive.basis0277, 0, (0,0,1), 79978310627058616295123887, 1968, [(slice064_001_0, false)]⟩
theorem ok064_0108 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0108 = true := by decide +kernel

def job064_0109 : Job table064 :=
  ⟨Adaptive.basis0069, some columns064_028, values064% Adaptive.basis0069, 0, (0,0,1), 98997052085532652686331761, 1969, [(slice064_001_0, false)]⟩
theorem ok064_0109 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0109 = true := by decide +kernel

def job064_0110 : Job table064 :=
  ⟨Adaptive.basis0070, some columns064_028, values064% Adaptive.basis0070, 0, (0,0,1), 99659986168901828104768690, 1969, [(slice064_001_0, false)]⟩
theorem ok064_0110 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0110 = true := by decide +kernel

def job064_0111 : Job table064 :=
  ⟨Adaptive.basis0071, some columns064_028, values064% Adaptive.basis0071, 0, (0,0,1), 100260796712717805514712227, 1970, [(slice064_001_0, false)]⟩
theorem ok064_0111 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0111 = true := by decide +kernel

def job064_0112 : Job table064 :=
  ⟨Adaptive.basis0072, some columns064_028, values064% Adaptive.basis0072, 0, (0,0,1), 100808238440831737089697472, 1970, [(slice064_001_0, false)]⟩
theorem ok064_0112 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0112 = true := by decide +kernel

def job064_0113 : Job table064 :=
  ⟨Adaptive.basis0073, some columns064_028, values064% Adaptive.basis0073, 0, (0,0,1), 101306443978208770662274220, 1971, [(slice064_001_0, false)]⟩
theorem ok064_0113 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0113 = true := by decide +kernel


end Stage7C.Sign
