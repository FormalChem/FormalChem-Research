import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns064008
import Stage7CClosure.SignColumns064009
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0138 : Job table064 :=
  ⟨Adaptive.basis0550, some columns064_034, values064% Adaptive.basis0550, 0, (0,0,1), 72972270585619240230990500, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0138 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0138 = true := by decide +kernel

def job064_0139 : Job table064 :=
  ⟨Adaptive.basis0455, some columns064_035, values064% Adaptive.basis0455, 0, (0,0,1), 72349347447655787634699286, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0139 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0139 = true := by decide +kernel

def job064_0140 : Job table064 :=
  ⟨Adaptive.basis0456, some columns064_035, values064% Adaptive.basis0456, 0, (0,0,1), 82622669927660920778411002, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0140 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0140 = true := by decide +kernel

def job064_0141 : Job table064 :=
  ⟨radial0071, some columns064_036, values064% radial0071, 0, (0,0,1), 72402704767200384694090909, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0141 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0141 = true := by decide +kernel

def job064_0142 : Job table064 :=
  ⟨radial0072, some columns064_036, values064% radial0072, 0, (0,0,1), 76741101676248138949976562, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0142 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0142 = true := by decide +kernel

def job064_0143 : Job table064 :=
  ⟨radial0073, some columns064_037, values064% radial0073, 0, (0,0,1), 56872180418275803826335784, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0143 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0143 = true := by decide +kernel


end Stage7C.Sign
