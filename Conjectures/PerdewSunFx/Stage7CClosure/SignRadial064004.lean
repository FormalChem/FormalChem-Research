import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignColumns064001
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0024 : Job table064 :=
  ⟨radial0021, some columns064_003, values064% radial0021, 0, (0,0,1), 8420096085724399471717290970, 1889, [(slice064_001_0, true)]⟩
theorem ok064_0024 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0024 = true := by decide +kernel

def job064_0025 : Job table064 :=
  ⟨radial0022, some columns064_003, values064% radial0022, 0, (0,0,1), 3475433404152609526483429967, 1892, [(slice064_001_0, true)]⟩
theorem ok064_0025 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0025 = true := by decide +kernel

def job064_0026 : Job table064 :=
  ⟨Adaptive.basis0583, some columns064_004, values064% Adaptive.basis0583, 0, (0,0,1), 3834938268799073341454053845, 1895, [(slice064_001_0, true)]⟩
theorem ok064_0026 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0026 = true := by decide +kernel

def job064_0027 : Job table064 :=
  ⟨Adaptive.basis0584, some columns064_004, values064% Adaptive.basis0584, 0, (0,0,1), 3838753471501656577219180320, 1898, [(slice064_001_0, true)]⟩
theorem ok064_0027 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0027 = true := by decide +kernel

def job064_0028 : Job table064 :=
  ⟨radial0023, some columns064_004, values064% radial0023, 0, (0,0,1), 299283795468929285527031113, 1900, [(slice064_001_0, true)]⟩
theorem ok064_0028 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0028 = true := by decide +kernel

def job064_0029 : Job table064 :=
  ⟨radial0024, some columns064_005, values064% radial0024, 0, (0,0,1), 354802474907413736385356238, 1906, [(slice064_001_0, false)]⟩
theorem ok064_0029 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0029 = true := by decide +kernel


end Stage7C.Sign
