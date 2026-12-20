import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns064007
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0120 : Job table064 :=
  ⟨Adaptive.basis0647, some columns064_029, values064% Adaptive.basis0647, 0, (0,0,1), 16663401835559469424381246, 1975, [(slice064_001_0, false)]⟩
theorem ok064_0120 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0120 = true := by decide +kernel

def job064_0121 : Job table064 :=
  ⟨radial0041, some columns064_029, values064% radial0041, 0, (0,0,1), 29330796635629594375582385, 1976, [(slice064_001_0, false)]⟩
theorem ok064_0121 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0121 = true := by decide +kernel

def job064_0122 : Job table064 :=
  ⟨Adaptive.basis0085, some columns064_030, values064% Adaptive.basis0085, 0, (0,0,1), 98325692733838058084021995, 1977, [(slice064_001_0, false)]⟩
theorem ok064_0122 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0122 = true := by decide +kernel

def job064_0123 : Job table064 :=
  ⟨Adaptive.basis0086, some columns064_030, values064% Adaptive.basis0086, 0, (0,0,1), 102556680480118071702509715, 1977, [(slice064_001_0, false)]⟩
theorem ok064_0123 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0123 = true := by decide +kernel

def job064_0124 : Job table064 :=
  ⟨radial0043, some columns064_030, values064% radial0043, 0, (0,0,1), 23603432976622481399279989, 1978, [(slice064_001_0, false)]⟩
theorem ok064_0124 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0124 = true := by decide +kernel

def job064_0125 : Job table064 :=
  ⟨Adaptive.basis0089, some columns064_030, values064% Adaptive.basis0089, 0, (0,0,1), 46692622103905799802041193, 1979, [(slice064_001_0, false)]⟩
theorem ok064_0125 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0125 = true := by decide +kernel


end Stage7C.Sign
