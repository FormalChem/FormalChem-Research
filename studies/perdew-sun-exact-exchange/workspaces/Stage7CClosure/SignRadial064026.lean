import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis012
import Stage7CClosure.SignColumns064011
import Stage7CClosure.SignColumns064012
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0156 : Job table064 :=
  ⟨Adaptive.basis0554, some columns064_047, values064% Adaptive.basis0554, 0, (0,0,1), 422001795256545153071721, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0156 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0156 = true := by decide +kernel

def job064_0157 : Job table064 :=
  ⟨radial0076, some columns064_048, values064% radial0076, 0, (0,0,1), 15435726749412238146881, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0157 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0157 = true := by decide +kernel

def job064_0158 : Job table064 :=
  ⟨radial0039, some columns064_048, values064% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0158 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0158 = true := by decide +kernel

def job064_0159 : Job table064 :=
  ⟨Adaptive.basis0624, some columns064_049, values064% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0159 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0159 = true := by decide +kernel

def job064_0160 : Job table064 :=
  ⟨Adaptive.basis0625, some columns064_050, values064% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0160 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0160 = true := by decide +kernel

def job064_0161 : Job table064 :=
  ⟨Adaptive.basis0121, some columns064_051, values064% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0161 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0161 = true := by decide +kernel


end Stage7C.Sign
