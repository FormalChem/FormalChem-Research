import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0018 : Job table064 :=
  ⟨Adaptive.basis0011, some columns064_002, values064% Adaptive.basis0011, 0, (0,0,1), 399261245396910152800520319768, 1761, [(slice064_001_0, true)]⟩
theorem ok064_0018 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0018 = true := by decide +kernel

def job064_0019 : Job table064 :=
  ⟨radial0062, some columns064_002, values064% radial0062, 0, (0,0,1), 883698935346627206924172091305, 1826, [(slice064_001_0, true)]⟩
theorem ok064_0019 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0019 = true := by decide +kernel

def job064_0020 : Job table064 :=
  ⟨radial0063, some columns064_002, values064% radial0063, 0, (0,0,1), 2372815292137077345723420695942, 1836, [(slice064_001_0, true)]⟩
theorem ok064_0020 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0020 = true := by decide +kernel

def job064_0021 : Job table064 :=
  ⟨radial0064, some columns064_002, values064% radial0064, 0, (0,0,1), 4843012729940200914725526969801, 1849, [(slice064_001_0, true)]⟩
theorem ok064_0021 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0021 = true := by decide +kernel

def job064_0022 : Job table064 :=
  ⟨Adaptive.basis0012, some columns064_003, values064% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice064_001_0, false)]⟩
theorem ok064_0022 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0022 = true := by decide +kernel

def job064_0023 : Job table064 :=
  ⟨Adaptive.basis0496, some columns064_003, values064% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice064_001_0, false)]⟩
theorem ok064_0023 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0023 = true := by decide +kernel


end Stage7C.Sign
