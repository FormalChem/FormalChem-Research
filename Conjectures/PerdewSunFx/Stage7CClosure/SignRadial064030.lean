import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0180 : Job table064 :=
  ⟨Adaptive.basis0134, some columns064_000, values064% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice064_001_0, false)]⟩
theorem ok064_0180 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0180 = true := by decide +kernel

def job064_0181 : Job table064 :=
  ⟨Adaptive.basis0135, some columns064_000, values064% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice064_001_0, false)]⟩
theorem ok064_0181 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0181 = true := by decide +kernel

def job064_0182 : Job table064 :=
  ⟨Adaptive.basis0492, some columns064_000, values064% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice064_001_0, false)]⟩
theorem ok064_0182 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0182 = true := by decide +kernel

def job064_0183 : Job table064 :=
  ⟨Adaptive.basis0136, some columns064_000, values064% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice064_001_0, false)]⟩
theorem ok064_0183 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0183 = true := by decide +kernel

def job064_0184 : Job table064 :=
  ⟨Adaptive.basis0137, some columns064_000, values064% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice064_001_0, false)]⟩
theorem ok064_0184 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0184 = true := by decide +kernel

def job064_0185 : Job table064 :=
  ⟨Adaptive.basis0138, some columns064_000, values064% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice064_001_0, false)]⟩
theorem ok064_0185 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0185 = true := by decide +kernel


end Stage7C.Sign
