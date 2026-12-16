import Stage7CClosure.AdaptiveBasis012
import Stage7CClosure.AdaptiveBasis013
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns064007
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0114 : Job table064 :=
  ⟨Adaptive.basis0074, some columns064_028, values064% Adaptive.basis0074, 0, (0,0,1), 101761611043911423326454415, 1971, [(slice064_001_0, false)]⟩
theorem ok064_0114 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0114 = true := by decide +kernel

def job064_0115 : Job table064 :=
  ⟨Adaptive.basis0075, some columns064_029, values064% Adaptive.basis0075, 0, (0,0,1), 87906209956361691897547575, 1972, [(slice064_001_0, false)]⟩
theorem ok064_0115 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0115 = true := by decide +kernel

def job064_0116 : Job table064 :=
  ⟨Adaptive.basis0076, some columns064_029, values064% Adaptive.basis0076, 0, (0,0,1), 92464618590707782127326728, 1972, [(slice064_001_0, false)]⟩
theorem ok064_0116 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0116 = true := by decide +kernel

def job064_0117 : Job table064 :=
  ⟨Adaptive.basis0077, some columns064_029, values064% Adaptive.basis0077, 0, (0,0,1), 96513976653883590701023101, 1973, [(slice064_001_0, false)]⟩
theorem ok064_0117 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0117 = true := by decide +kernel

def job064_0118 : Job table064 :=
  ⟨Adaptive.basis0078, some columns064_029, values064% Adaptive.basis0078, 0, (0,0,1), 100104051803749812960398431, 1973, [(slice064_001_0, false)]⟩
theorem ok064_0118 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0118 = true := by decide +kernel

def job064_0119 : Job table064 :=
  ⟨radial0037, some columns064_029, values064% radial0037, 0, (0,0,1), 12237218582822746378315478, 1974, [(slice064_001_0, false)]⟩
theorem ok064_0119 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0119 = true := by decide +kernel


end Stage7C.Sign
