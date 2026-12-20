import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignColumns064006
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0102 : Job table064 :=
  ⟨Adaptive.basis0168, some columns064_026, values064% Adaptive.basis0168, 0, (0,0,1), 79845972370768407418423255, 1965, [(slice064_001_0, false)]⟩
theorem ok064_0102 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0102 = true := by decide +kernel

def job064_0103 : Job table064 :=
  ⟨Adaptive.basis0169, some columns064_027, values064% Adaptive.basis0169, 0, (0,0,1), 56673751622049344378284442, 1965, [(slice064_001_0, false)]⟩
theorem ok064_0103 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0103 = true := by decide +kernel

def job064_0104 : Job table064 :=
  ⟨Adaptive.basis0170, some columns064_027, values064% Adaptive.basis0170, 0, (0,0,1), 62753205157457326620608923, 1966, [(slice064_001_0, false)]⟩
theorem ok064_0104 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0104 = true := by decide +kernel

def job064_0105 : Job table064 :=
  ⟨Adaptive.basis0171, some columns064_027, values064% Adaptive.basis0171, 0, (0,0,1), 68121036178968350162594500, 1966, [(slice064_001_0, false)]⟩
theorem ok064_0105 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0105 = true := by decide +kernel

def job064_0106 : Job table064 :=
  ⟨Adaptive.basis0172, some columns064_027, values064% Adaptive.basis0172, 0, (0,0,1), 72791546339806354773431710, 1967, [(slice064_001_0, false)]⟩
theorem ok064_0106 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0106 = true := by decide +kernel

def job064_0107 : Job table064 :=
  ⟨Adaptive.basis0276, some columns064_027, values064% Adaptive.basis0276, 0, (0,0,1), 76830819221816585768353649, 1967, [(slice064_001_0, false)]⟩
theorem ok064_0107 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0107 = true := by decide +kernel


end Stage7C.Sign
