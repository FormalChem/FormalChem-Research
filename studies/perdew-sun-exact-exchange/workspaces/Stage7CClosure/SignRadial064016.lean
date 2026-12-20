import Stage7CClosure.AdaptiveBasis027
import Stage7CClosure.SignColumns064006
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0096 : Job table064 :=
  ⟨Adaptive.basis0162, some columns064_025, values064% Adaptive.basis0162, 0, (0,0,1), 83872533834301357866053635, 1961, [(slice064_001_0, false)]⟩
theorem ok064_0096 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0096 = true := by decide +kernel

def job064_0097 : Job table064 :=
  ⟨Adaptive.basis0163, some columns064_025, values064% Adaptive.basis0163, 0, (0,0,1), 83841845244781961365412054, 1962, [(slice064_001_0, false)]⟩
theorem ok064_0097 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0097 = true := by decide +kernel

def job064_0098 : Job table064 :=
  ⟨Adaptive.basis0164, some columns064_026, values064% Adaptive.basis0164, 0, (0,0,1), 75529615346010241487376362, 1962, [(slice064_001_0, false)]⟩
theorem ok064_0098 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0098 = true := by decide +kernel

def job064_0099 : Job table064 :=
  ⟨Adaptive.basis0165, some columns064_026, values064% Adaptive.basis0165, 0, (0,0,1), 76982990453371050930260496, 1963, [(slice064_001_0, false)]⟩
theorem ok064_0099 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0099 = true := by decide +kernel

def job064_0100 : Job table064 :=
  ⟨Adaptive.basis0166, some columns064_026, values064% Adaptive.basis0166, 0, (0,0,1), 78164219192054608159907535, 1963, [(slice064_001_0, false)]⟩
theorem ok064_0100 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0100 = true := by decide +kernel

def job064_0101 : Job table064 :=
  ⟨Adaptive.basis0167, some columns064_026, values064% Adaptive.basis0167, 0, (0,0,1), 79106472554188841795208849, 1964, [(slice064_001_0, false)]⟩
theorem ok064_0101 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0101 = true := by decide +kernel


end Stage7C.Sign
