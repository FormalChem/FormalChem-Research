import Stage7CClosure.AdaptiveBasis034
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns063011
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0108 : Job table063 :=
  ⟨radial0038, some columns063_044, values063% radial0038, 0, (0,0,1), 2229305256681144759902813, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0108 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0108 = true := by decide +kernel

def job063_0109 : Job table063 :=
  ⟨Adaptive.basis0553, some columns063_045, values063% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0109 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0109 = true := by decide +kernel

def job063_0110 : Job table063 :=
  ⟨Adaptive.basis0554, some columns063_046, values063% Adaptive.basis0554, 0, (0,0,1), 234829817485060034787394, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0110 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0110 = true := by decide +kernel

def job063_0111 : Job table063 :=
  ⟨Adaptive.basis0623, some columns063_046, values063% Adaptive.basis0623, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0111 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0111 = true := by decide +kernel

def job063_0112 : Job table063 :=
  ⟨Adaptive.basis0207, some columns063_047, values063% Adaptive.basis0207, 0, (0,0,1), 1339692866817315174700373, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0112 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0112 = true := by decide +kernel

def job063_0113 : Job table063 :=
  ⟨radial0039, some columns063_047, values063% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0113 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0113 = true := by decide +kernel


end Stage7C.Sign
