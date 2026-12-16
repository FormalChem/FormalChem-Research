import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns064000
import Stage7CClosure.SignColumns064013
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0162 : Job table064 :=
  ⟨Adaptive.basis0486, some columns064_052, values064% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0162 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0162 = true := by decide +kernel

def job064_0163 : Job table064 :=
  ⟨Adaptive.basis0559, some columns064_053, values064% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0163 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0163 = true := by decide +kernel

def job064_0164 : Job table064 :=
  ⟨Adaptive.basis0342, some columns064_054, values064% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0164 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0164 = true := by decide +kernel

def job064_0165 : Job table064 :=
  ⟨Adaptive.basis0487, some columns064_055, values064% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0165 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0165 = true := by decide +kernel

def job064_0166 : Job table064 :=
  ⟨Adaptive.basis0561, some columns064_000, values064% Adaptive.basis0561, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0166 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0166 = true := by decide +kernel

def job064_0167 : Job table064 :=
  ⟨Adaptive.basis0626, some columns064_000, values064% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice064_001_0, false)]⟩
theorem ok064_0167 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0167 = true := by decide +kernel


end Stage7C.Sign
