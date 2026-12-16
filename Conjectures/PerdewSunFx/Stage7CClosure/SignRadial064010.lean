import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.SignColumns064003
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0060 : Job table064 :=
  ⟨Adaptive.basis0146, some columns064_013, values064% Adaptive.basis0146, 0, (0,0,1), 30520992458305247676109083, 1935, [(slice064_001_0, false)]⟩
theorem ok064_0060 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0060 = true := by decide +kernel

def job064_0061 : Job table064 :=
  ⟨Adaptive.basis0147, some columns064_014, values064% Adaptive.basis0147, 0, (0,0,1), 33335156452416327095953733, 1936, [(slice064_001_0, false)]⟩
theorem ok064_0061 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0061 = true := by decide +kernel

def job064_0062 : Job table064 :=
  ⟨Adaptive.basis0148, some columns064_014, values064% Adaptive.basis0148, 0, (0,0,1), 46805952559259345808067603, 1937, [(slice064_001_0, false)]⟩
theorem ok064_0062 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0062 = true := by decide +kernel

def job064_0063 : Job table064 :=
  ⟨Adaptive.basis0249, some columns064_014, values064% Adaptive.basis0249, 0, (0,0,1), 57320085071225338478496602, 1938, [(slice064_001_0, false)]⟩
theorem ok064_0063 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0063 = true := by decide +kernel

def job064_0064 : Job table064 :=
  ⟨Adaptive.basis0250, some columns064_014, values064% Adaptive.basis0250, 0, (0,0,1), 65141733946316758843346132, 1939, [(slice064_001_0, false)]⟩
theorem ok064_0064 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0064 = true := by decide +kernel

def job064_0065 : Job table064 :=
  ⟨Adaptive.basis0251, some columns064_014, values064% Adaptive.basis0251, 0, (0,0,1), 72255147920908825064809916, 1939, [(slice064_001_0, false)]⟩
theorem ok064_0065 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0065 = true := by decide +kernel


end Stage7C.Sign
