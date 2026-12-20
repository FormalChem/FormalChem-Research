import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns064011
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0150 : Job table064 :=
  ⟨radial0055, some columns064_044, values064% radial0055, 0, (0,0,1), 15835822562828466027072030, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0150 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0150 = true := by decide +kernel

def job064_0151 : Job table064 :=
  ⟨radial0056, some columns064_044, values064% radial0056, 0, (0,0,1), 18528745151104763806846854, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0151 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0151 = true := by decide +kernel

def job064_0152 : Job table064 :=
  ⟨radial0057, some columns064_044, values064% radial0057, 0, (0,0,1), 10269110812275475298395135, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0152 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0152 = true := by decide +kernel

def job064_0153 : Job table064 :=
  ⟨radial0075, some columns064_045, values064% radial0075, 0, (0,0,1), 10401942825827979084984159, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0153 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0153 = true := by decide +kernel

def job064_0154 : Job table064 :=
  ⟨radial0038, some columns064_045, values064% radial0038, 0, (0,0,1), 3793439994654841119531727, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0154 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0154 = true := by decide +kernel

def job064_0155 : Job table064 :=
  ⟨Adaptive.basis0553, some columns064_046, values064% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0155 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0155 = true := by decide +kernel


end Stage7C.Sign
