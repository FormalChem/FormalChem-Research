import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0174 : Job table064 :=
  ⟨Adaptive.basis0345, some columns064_000, values064% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice064_001_0, false)]⟩
theorem ok064_0174 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0174 = true := by decide +kernel

def job064_0175 : Job table064 :=
  ⟨Adaptive.basis0491, some columns064_000, values064% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice064_001_0, false)]⟩
theorem ok064_0175 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0175 = true := by decide +kernel

def job064_0176 : Job table064 :=
  ⟨Adaptive.basis0222, some columns064_000, values064% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice064_001_0, false)]⟩
theorem ok064_0176 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0176 = true := by decide +kernel

def job064_0177 : Job table064 :=
  ⟨Adaptive.basis0132, some columns064_000, values064% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice064_001_0, false)]⟩
theorem ok064_0177 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0177 = true := by decide +kernel

def job064_0178 : Job table064 :=
  ⟨Adaptive.basis0133, some columns064_000, values064% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice064_001_0, false)]⟩
theorem ok064_0178 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0178 = true := by decide +kernel

def job064_0179 : Job table064 :=
  ⟨Adaptive.basis0346, some columns064_000, values064% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice064_001_0, false)]⟩
theorem ok064_0179 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0179 = true := by decide +kernel


end Stage7C.Sign
