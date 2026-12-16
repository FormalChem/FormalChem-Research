import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.SignColumns064002
import Stage7CClosure.SignColumns064003
import Stage7CClosure.SignWindows064000
import Stage7CClosure.SignWindows064001
import Stage7CClosure.SignWindows064002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0054 : Job table064 :=
  ⟨Adaptive.basis0372, some columns064_011, values064% Adaptive.basis0372, 0, (0,0,1), 101518542649110511918378387, 1930, [(slice064_001_0, true)]⟩
theorem ok064_0054 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0054 = true := by decide +kernel

def job064_0055 : Job table064 :=
  ⟨Adaptive.basis0239, some columns064_011, values064% Adaptive.basis0239, 0, (0,0,1), 13554512626956743807968693, 1931, [(slice064_000_0, false), (slice064_002_0, true)]⟩
theorem ok064_0055 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0055 = true := by decide +kernel

def job064_0056 : Job table064 :=
  ⟨Adaptive.basis0240, some columns064_011, values064% Adaptive.basis0240, 0, (0,0,1), 16288333184378103472115664, 1932, [(slice064_001_0, false)]⟩
theorem ok064_0056 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0056 = true := by decide +kernel

def job064_0057 : Job table064 :=
  ⟨Adaptive.basis0241, some columns064_012, values064% Adaptive.basis0241, 0, (0,0,1), 10394912478384982395333481, 1933, [(slice064_001_0, false)]⟩
theorem ok064_0057 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0057 = true := by decide +kernel

def job064_0058 : Job table064 :=
  ⟨Adaptive.basis0242, some columns064_012, values064% Adaptive.basis0242, 0, (0,0,1), 23556393761772740529668893, 1933, [(slice064_001_0, false)]⟩
theorem ok064_0058 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0058 = true := by decide +kernel

def job064_0059 : Job table064 :=
  ⟨Adaptive.basis0145, some columns064_013, values064% Adaptive.basis0145, 0, (0,0,1), 22174896437739388250350529, 1934, [(slice064_001_0, false)]⟩
theorem ok064_0059 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0059 = true := by decide +kernel


end Stage7C.Sign
