import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignColumns064003
import Stage7CClosure.SignColumns064004
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0066 : Job table064 :=
  ⟨Adaptive.basis0252, some columns064_015, values064% Adaptive.basis0252, 0, (0,0,1), 78628638447852754104923722, 1940, [(slice064_001_0, false)]⟩
theorem ok064_0066 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0066 = true := by decide +kernel

def job064_0067 : Job table064 :=
  ⟨Adaptive.basis0253, some columns064_015, values064% Adaptive.basis0253, 0, (0,0,1), 86273423444626654062172642, 1941, [(slice064_001_0, false)]⟩
theorem ok064_0067 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0067 = true := by decide +kernel

def job064_0068 : Job table064 :=
  ⟨Adaptive.basis0254, some columns064_015, values064% Adaptive.basis0254, 0, (0,0,1), 77350547086830508230522240, 1942, [(slice064_001_0, false)]⟩
theorem ok064_0068 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0068 = true := by decide +kernel

def job064_0069 : Job table064 :=
  ⟨Adaptive.basis0255, some columns064_015, values064% Adaptive.basis0255, 0, (0,0,1), 92041381615906954776825883, 1942, [(slice064_001_0, false)]⟩
theorem ok064_0069 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0069 = true := by decide +kernel

def job064_0070 : Job table064 :=
  ⟨Adaptive.basis0256, some columns064_016, values064% Adaptive.basis0256, 0, (0,0,1), 93402091216691766991660290, 1943, [(slice064_001_0, false)]⟩
theorem ok064_0070 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0070 = true := by decide +kernel

def job064_0071 : Job table064 :=
  ⟨Adaptive.basis0257, some columns064_016, values064% Adaptive.basis0257, 0, (0,0,1), 78184952964027453560073810, 1944, [(slice064_001_0, false)]⟩
theorem ok064_0071 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0071 = true := by decide +kernel


end Stage7C.Sign
