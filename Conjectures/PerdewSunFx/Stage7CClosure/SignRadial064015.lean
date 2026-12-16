import Stage7CClosure.AdaptiveBasis026
import Stage7CClosure.SignColumns064005
import Stage7CClosure.SignColumns064006
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0090 : Job table064 :=
  ⟨Adaptive.basis0156, some columns064_023, values064% Adaptive.basis0156, 0, (0,0,1), 59161789155646798456080623, 1957, [(slice064_001_0, false)]⟩
theorem ok064_0090 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0090 = true := by decide +kernel

def job064_0091 : Job table064 :=
  ⟨Adaptive.basis0157, some columns064_023, values064% Adaptive.basis0157, 0, (0,0,1), 64339948045699350819405492, 1958, [(slice064_001_0, false)]⟩
theorem ok064_0091 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0091 = true := by decide +kernel

def job064_0092 : Job table064 :=
  ⟨Adaptive.basis0158, some columns064_024, values064% Adaptive.basis0158, 0, (0,0,1), 68730765106974725084555582, 1959, [(slice064_001_0, false)]⟩
theorem ok064_0092 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0092 = true := by decide +kernel

def job064_0093 : Job table064 :=
  ⟨Adaptive.basis0159, some columns064_024, values064% Adaptive.basis0159, 0, (0,0,1), 73414329238093548136933254, 1959, [(slice064_001_0, false)]⟩
theorem ok064_0093 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0093 = true := by decide +kernel

def job064_0094 : Job table064 :=
  ⟨Adaptive.basis0160, some columns064_024, values064% Adaptive.basis0160, 0, (0,0,1), 77583476842473268420209142, 1960, [(slice064_001_0, false)]⟩
theorem ok064_0094 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0094 = true := by decide +kernel

def job064_0095 : Job table064 :=
  ⟨Adaptive.basis0161, some columns064_025, values064% Adaptive.basis0161, 0, (0,0,1), 81078374329777983444214357, 1960, [(slice064_001_0, false)]⟩
theorem ok064_0095 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0095 = true := by decide +kernel


end Stage7C.Sign
