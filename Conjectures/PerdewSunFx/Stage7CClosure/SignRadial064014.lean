import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis045
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignColumns064005
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0084 : Job table064 :=
  ⟨Adaptive.basis0404, some columns064_020, values064% Adaptive.basis0404, 0, (0,0,1), 99278292432778880022699580, 1953, [(slice064_001_0, false)]⟩
theorem ok064_0084 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0084 = true := by decide +kernel

def job064_0085 : Job table064 :=
  ⟨Adaptive.basis0270, some columns064_021, values064% Adaptive.basis0270, 0, (0,0,1), 95050808026568750629994434, 1954, [(slice064_001_0, false)]⟩
theorem ok064_0085 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0085 = true := by decide +kernel

def job064_0086 : Job table064 :=
  ⟨Adaptive.basis0271, some columns064_021, values064% Adaptive.basis0271, 0, (0,0,1), 93132976461544001889952656, 1955, [(slice064_001_0, false)]⟩
theorem ok064_0086 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0086 = true := by decide +kernel

def job064_0087 : Job table064 :=
  ⟨Adaptive.basis0272, some columns064_021, values064% Adaptive.basis0272, 0, (0,0,1), 91277330441848284124959849, 1955, [(slice064_001_0, false)]⟩
theorem ok064_0087 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0087 = true := by decide +kernel

def job064_0088 : Job table064 :=
  ⟨Adaptive.basis0273, some columns064_022, values064% Adaptive.basis0273, 0, (0,0,1), 88342978834402091841196943, 1956, [(slice064_001_0, false)]⟩
theorem ok064_0088 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0088 = true := by decide +kernel

def job064_0089 : Job table064 :=
  ⟨Adaptive.basis0155, some columns064_022, values064% Adaptive.basis0155, 0, (0,0,1), 87437030928180492360476439, 1957, [(slice064_001_0, false)]⟩
theorem ok064_0089 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0089 = true := by decide +kernel


end Stage7C.Sign
