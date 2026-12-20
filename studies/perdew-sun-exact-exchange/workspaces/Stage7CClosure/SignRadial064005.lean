import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignColumns064001
import Stage7CClosure.SignColumns064002
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0030 : Job table064 :=
  ⟨radial0065, some columns064_006, values064% radial0065, 0, (0,0,1), 1340141051705548956535199953, 1910, [(slice064_001_0, false)]⟩
theorem ok064_0030 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0030 = true := by decide +kernel

def job064_0031 : Job table064 :=
  ⟨radial0066, some columns064_006, values064% radial0066, 0, (0,0,1), 1111440234630087083533253827, 1913, [(slice064_001_0, false)]⟩
theorem ok064_0031 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0031 = true := by decide +kernel

def job064_0032 : Job table064 :=
  ⟨radial0048, some columns064_007, values064% radial0048, 0, (0,0,1), 773939254705400732205800328, 1915, [(slice064_001_0, false)]⟩
theorem ok064_0032 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0032 = true := by decide +kernel

def job064_0033 : Job table064 :=
  ⟨radial0049, some columns064_008, values064% radial0049, 0, (0,0,1), 147341237545763330985484272, 1917, [(slice064_001_0, false)]⟩
theorem ok064_0033 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0033 = true := by decide +kernel

def job064_0034 : Job table064 :=
  ⟨radial0067, some columns064_008, values064% radial0067, 0, (0,0,1), 374523366839074524257763388, 1919, [(slice064_001_0, false)]⟩
theorem ok064_0034 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0034 = true := by decide +kernel

def job064_0035 : Job table064 :=
  ⟨radial0068, some columns064_008, values064% radial0068, 0, (0,0,1), 183632894357077064130832581, 1920, [(slice064_001_0, false)]⟩
theorem ok064_0035 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0035 = true := by decide +kernel


end Stage7C.Sign
