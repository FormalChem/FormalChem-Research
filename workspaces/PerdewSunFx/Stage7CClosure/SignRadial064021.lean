import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns064007
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0126 : Job table064 :=
  ⟨Adaptive.basis0090, some columns064_030, values064% Adaptive.basis0090, 0, (0,0,1), 60946579735939486252074696, 1980, [(slice064_001_0, false)]⟩
theorem ok064_0126 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0126 = true := by decide +kernel

def job064_0127 : Job table064 :=
  ⟨Adaptive.basis0091, some columns064_030, values064% Adaptive.basis0091, 0, (0,0,1), 65963652444445584131672794, 1981, [(slice064_001_0, false)]⟩
theorem ok064_0127 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0127 = true := by decide +kernel

def job064_0128 : Job table064 :=
  ⟨radial0044, some columns064_031, values064% radial0044, 0, (0,0,1), 52197781505313281797101814, 1982, [(slice064_001_0, false)]⟩
theorem ok064_0128 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0128 = true := by decide +kernel

def job064_0129 : Job table064 :=
  ⟨radial0045, some columns064_031, values064% radial0045, 0, (0,0,1), 67637172211917890216805841, 1983, [(slice064_001_0, false)]⟩
theorem ok064_0129 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0129 = true := by decide +kernel

def job064_0130 : Job table064 :=
  ⟨Adaptive.basis0608, some columns064_031, values064% Adaptive.basis0608, 0, (0,0,1), 79018618986913322799168296, 1984, [(slice064_001_0, false)]⟩
theorem ok064_0130 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0130 = true := by decide +kernel

def job064_0131 : Job table064 :=
  ⟨Adaptive.basis0609, some columns064_031, values064% Adaptive.basis0609, 0, (0,0,1), 85518491633355778414939195, 1985, [(slice064_001_0, false)]⟩
theorem ok064_0131 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0131 = true := by decide +kernel


end Stage7C.Sign
