import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.AdaptiveBasis091
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignColumns064007
import Stage7CClosure.SignColumns064008
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0132 : Job table064 :=
  ⟨Adaptive.basis0610, some columns064_031, values064% Adaptive.basis0610, 0, (0,0,1), 87748394651226097903828672, 1985, [(slice064_001_0, false)]⟩
theorem ok064_0132 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0132 = true := by decide +kernel

def job064_0133 : Job table064 :=
  ⟨Adaptive.basis0611, some columns064_032, values064% Adaptive.basis0611, 0, (0,0,1), 81577552129824872025086714, 1986, [(slice064_001_0, false)]⟩
theorem ok064_0133 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0133 = true := by decide +kernel

def job064_0134 : Job table064 :=
  ⟨Adaptive.basis0612, some columns064_032, values064% Adaptive.basis0612, 0, (0,0,1), 81577995533510275069856070, 1987, [(slice064_001_0, false)]⟩
theorem ok064_0134 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0134 = true := by decide +kernel

def job064_0135 : Job table064 :=
  ⟨Adaptive.basis0613, some columns064_033, values064% Adaptive.basis0613, 0, (0,0,1), 95810105580533115039799015, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0135 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0135 = true := by decide +kernel

def job064_0136 : Job table064 :=
  ⟨Adaptive.basis0454, some columns064_033, values064% Adaptive.basis0454, 0, (0,0,1), 15310036713446595766284476, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0136 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0136 = true := by decide +kernel

def job064_0137 : Job table064 :=
  ⟨Adaptive.basis0549, some columns064_034, values064% Adaptive.basis0549, 0, (0,0,1), 53357115739227334121520994, 1988, [(slice064_001_0, false)]⟩
theorem ok064_0137 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0137 = true := by decide +kernel


end Stage7C.Sign
