import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis084
import Stage7CClosure.SignColumns064002
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0048 : Job table064 :=
  ⟨Adaptive.basis0506, some columns064_010, values064% Adaptive.basis0506, 0, (0,0,1), 114834449802131206422465544, 1928, [(slice064_001_0, true)]⟩
theorem ok064_0048 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0048 = true := by decide +kernel

def job064_0049 : Job table064 :=
  ⟨Adaptive.basis0507, some columns064_011, values064% Adaptive.basis0507, 0, (0,0,1), 103829616873313448679984161, 1928, [(slice064_001_0, true)]⟩
theorem ok064_0049 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0049 = true := by decide +kernel

def job064_0050 : Job table064 :=
  ⟨Adaptive.basis0508, some columns064_011, values064% Adaptive.basis0508, 0, (0,0,1), 103867585803869052695326014, 1929, [(slice064_001_0, true)]⟩
theorem ok064_0050 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0050 = true := by decide +kernel

def job064_0051 : Job table064 :=
  ⟨Adaptive.basis0369, some columns064_011, values064% Adaptive.basis0369, 0, (0,0,1), 103376362025827566544633275, 1929, [(slice064_001_0, true)]⟩
theorem ok064_0051 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0051 = true := by decide +kernel

def job064_0052 : Job table064 :=
  ⟨Adaptive.basis0370, some columns064_011, values064% Adaptive.basis0370, 0, (0,0,1), 102670513864563124522372373, 1929, [(slice064_001_0, true)]⟩
theorem ok064_0052 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0052 = true := by decide +kernel

def job064_0053 : Job table064 :=
  ⟨Adaptive.basis0371, some columns064_011, values064% Adaptive.basis0371, 0, (0,0,1), 102664929782081413013829211, 1930, [(slice064_001_0, true)]⟩
theorem ok064_0053 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0053 = true := by decide +kernel


end Stage7C.Sign
