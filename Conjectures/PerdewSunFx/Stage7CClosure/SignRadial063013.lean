import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns063007
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0078 : Job table063 :=
  ⟨radial0036, some columns063_029, values063% radial0036, 0, (0,0,1), 45299964137423780190903488, 1973, [(slice063_001_0, false)]⟩
theorem ok063_0078 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0078 = true := by decide +kernel

def job063_0079 : Job table063 :=
  ⟨radial0037, some columns063_029, values063% radial0037, 0, (0,0,1), 58076279640030358118580165, 1974, [(slice063_001_0, false)]⟩
theorem ok063_0079 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0079 = true := by decide +kernel

def job063_0080 : Job table063 :=
  ⟨Adaptive.basis0647, some columns063_029, values063% Adaptive.basis0647, 0, (0,0,1), 60761270153592473557585768, 1975, [(slice063_001_0, false)]⟩
theorem ok063_0080 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0080 = true := by decide +kernel

def job063_0081 : Job table063 :=
  ⟨radial0041, some columns063_029, values063% radial0041, 0, (0,0,1), 67070028178030155997122050, 1976, [(slice063_001_0, false)]⟩
theorem ok063_0081 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0081 = true := by decide +kernel

def job063_0082 : Job table063 :=
  ⟨radial0042, some columns063_030, values063% radial0042, 0, (0,0,1), 44477940240757160393086297, 1977, [(slice063_001_0, false)]⟩
theorem ok063_0082 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0082 = true := by decide +kernel

def job063_0083 : Job table063 :=
  ⟨radial0043, some columns063_030, values063% radial0043, 0, (0,0,1), 63339459016435509761933380, 1978, [(slice063_001_0, false)]⟩
theorem ok063_0083 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0083 = true := by decide +kernel


end Stage7C.Sign
