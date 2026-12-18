import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.AdaptiveBasis058
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignColumns064002
import Stage7CClosure.SignWindows064000
import Stage7CClosure.SignWindows064001
import Stage7CClosure.SignWindows064002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0036 : Job table064 :=
  ⟨Adaptive.basis0351, some columns064_008, values064% Adaptive.basis0351, 0, (0,0,1), 18691380247930602817255792, 1921, [(slice064_000_0, false), (slice064_002_0, false)]⟩
theorem ok064_0036 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0036 = true := by decide +kernel

def job064_0037 : Job table064 :=
  ⟨radial0069, some columns064_008, values064% radial0069, 0, (0,0,1), 96424365966555927569136756, 1922, [(slice064_001_0, false)]⟩
theorem ok064_0037 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0037 = true := by decide +kernel

def job064_0038 : Job table064 :=
  ⟨radial0070, some columns064_008, values064% radial0070, 0, (0,0,1), 98450454977163161832015170, 1923, [(slice064_001_0, false)]⟩
theorem ok064_0038 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0038 = true := by decide +kernel

def job064_0039 : Job table064 :=
  ⟨Adaptive.basis0228, some columns064_009, values064% Adaptive.basis0228, 0, (0,0,1), 85087375831108566890044922, 1923, [(slice064_001_0, false)]⟩
theorem ok064_0039 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0039 = true := by decide +kernel

def job064_0040 : Job table064 :=
  ⟨Adaptive.basis0229, some columns064_009, values064% Adaptive.basis0229, 0, (0,0,1), 90783459091018418002778711, 1924, [(slice064_001_0, false)]⟩
theorem ok064_0040 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0040 = true := by decide +kernel

def job064_0041 : Job table064 :=
  ⟨Adaptive.basis0230, some columns064_009, values064% Adaptive.basis0230, 0, (0,0,1), 95572332064470107230678165, 1924, [(slice064_001_0, false)]⟩
theorem ok064_0041 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0041 = true := by decide +kernel


end Stage7C.Sign
