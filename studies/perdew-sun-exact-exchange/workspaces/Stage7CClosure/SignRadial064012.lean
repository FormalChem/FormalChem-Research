import Stage7CClosure.AdaptiveBasis043
import Stage7CClosure.SignColumns064004
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0072 : Job table064 :=
  ⟨Adaptive.basis0258, some columns064_016, values064% Adaptive.basis0258, 0, (0,0,1), 79396927555728362947038006, 1945, [(slice064_001_0, false)]⟩
theorem ok064_0072 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0072 = true := by decide +kernel

def job064_0073 : Job table064 :=
  ⟨Adaptive.basis0259, some columns064_016, values064% Adaptive.basis0259, 0, (0,0,1), 80432849429257850865870961, 1946, [(slice064_001_0, false)]⟩
theorem ok064_0073 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0073 = true := by decide +kernel

def job064_0074 : Job table064 :=
  ⟨Adaptive.basis0260, some columns064_017, values064% Adaptive.basis0260, 0, (0,0,1), 80617567937200296778742060, 1946, [(slice064_001_0, false)]⟩
theorem ok064_0074 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0074 = true := by decide +kernel

def job064_0075 : Job table064 :=
  ⟨Adaptive.basis0261, some columns064_017, values064% Adaptive.basis0261, 0, (0,0,1), 83981358575550652832841391, 1947, [(slice064_001_0, false)]⟩
theorem ok064_0075 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0075 = true := by decide +kernel

def job064_0076 : Job table064 :=
  ⟨Adaptive.basis0262, some columns064_018, values064% Adaptive.basis0262, 0, (0,0,1), 74181425251054060817764748, 1948, [(slice064_001_0, false)]⟩
theorem ok064_0076 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0076 = true := by decide +kernel

def job064_0077 : Job table064 :=
  ⟨Adaptive.basis0263, some columns064_018, values064% Adaptive.basis0263, 0, (0,0,1), 80357593050270106528711837, 1948, [(slice064_001_0, false)]⟩
theorem ok064_0077 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0077 = true := by decide +kernel


end Stage7C.Sign
