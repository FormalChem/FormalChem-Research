import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns064009
import Stage7CClosure.SignColumns064010
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0144 : Job table064 :=
  ⟨radial0074, some columns064_038, values064% radial0074, 0, (0,0,1), 71093222653569269675540125, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0144 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0144 = true := by decide +kernel

def job064_0145 : Job table064 :=
  ⟨Adaptive.basis0459, some columns064_039, values064% Adaptive.basis0459, 0, (0,0,1), 1342336865652706942987334, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0145 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0145 = true := by decide +kernel

def job064_0146 : Job table064 :=
  ⟨Adaptive.basis0460, some columns064_040, values064% Adaptive.basis0460, 0, (0,0,1), 15113867839457093295015561, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0146 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0146 = true := by decide +kernel

def job064_0147 : Job table064 :=
  ⟨radial0046, some columns064_041, values064% radial0046, 0, (0,0,1), 22331954185094266349435009, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0147 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0147 = true := by decide +kernel

def job064_0148 : Job table064 :=
  ⟨radial0047, some columns064_042, values064% radial0047, 0, (0,0,1), 22966164383631995394008647, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0148 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0148 = true := by decide +kernel

def job064_0149 : Job table064 :=
  ⟨Adaptive.basis0552, some columns064_043, values064% Adaptive.basis0552, 0, (0,0,1), 5993638748391944218228698, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0149 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0149 = true := by decide +kernel


end Stage7C.Sign
