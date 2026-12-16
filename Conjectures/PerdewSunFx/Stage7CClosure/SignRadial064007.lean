import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns064002
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0042 : Job table064 :=
  ⟨Adaptive.basis0231, some columns064_009, values064% Adaptive.basis0231, 0, (0,0,1), 99647388852323879064305228, 1925, [(slice064_001_0, false)]⟩
theorem ok064_0042 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0042 = true := by decide +kernel

def job064_0043 : Job table064 :=
  ⟨Adaptive.basis0232, some columns064_009, values064% Adaptive.basis0232, 0, (0,0,1), 108531291080767591686051464, 1925, [(slice064_001_0, false)]⟩
theorem ok064_0043 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0043 = true := by decide +kernel

def job064_0044 : Job table064 :=
  ⟨Adaptive.basis0233, some columns064_010, values064% Adaptive.basis0233, 0, (0,0,1), 122441701077378976993387955, 1926, [(slice064_001_0, true)]⟩
theorem ok064_0044 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0044 = true := by decide +kernel

def job064_0045 : Job table064 :=
  ⟨Adaptive.basis0234, some columns064_010, values064% Adaptive.basis0234, 0, (0,0,1), 120940890808325793102702800, 1926, [(slice064_001_0, true)]⟩
theorem ok064_0045 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0045 = true := by decide +kernel

def job064_0046 : Job table064 :=
  ⟨Adaptive.basis0235, some columns064_010, values064% Adaptive.basis0235, 0, (0,0,1), 119229565810251997811819811, 1927, [(slice064_001_0, true)]⟩
theorem ok064_0046 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0046 = true := by decide +kernel

def job064_0047 : Job table064 :=
  ⟨Adaptive.basis0505, some columns064_010, values064% Adaptive.basis0505, 0, (0,0,1), 117056853945524095783671067, 1927, [(slice064_001_0, true)]⟩
theorem ok064_0047 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0047 = true := by decide +kernel


end Stage7C.Sign
