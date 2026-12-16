import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0168 : Job table064 :=
  ⟨Adaptive.basis0627, some columns064_000, values064% Adaptive.basis0627, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0168 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0168 = true := by decide +kernel

def job064_0169 : Job table064 :=
  ⟨Adaptive.basis0220, some columns064_000, values064% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice064_001_0, false)]⟩
theorem ok064_0169 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0169 = true := by decide +kernel

def job064_0170 : Job table064 :=
  ⟨Adaptive.basis0128, some columns064_000, values064% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice064_001_0, false)]⟩
theorem ok064_0170 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0170 = true := by decide +kernel

def job064_0171 : Job table064 :=
  ⟨Adaptive.basis0129, some columns064_000, values064% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice064_001_0, false)]⟩
theorem ok064_0171 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0171 = true := by decide +kernel

def job064_0172 : Job table064 :=
  ⟨Adaptive.basis0344, some columns064_000, values064% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice064_001_0, false)]⟩
theorem ok064_0172 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0172 = true := by decide +kernel

def job064_0173 : Job table064 :=
  ⟨Adaptive.basis0221, some columns064_000, values064% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice064_001_0, false)]⟩
theorem ok064_0173 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0173 = true := by decide +kernel


end Stage7C.Sign
