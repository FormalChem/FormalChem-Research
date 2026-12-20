import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.AdaptiveBasis101
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns063007
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0084 : Job table063 :=
  ⟨Adaptive.basis0089, some columns063_030, values063% Adaptive.basis0089, 0, (0,0,1), 78236275333615384107183213, 1979, [(slice063_001_0, false)]⟩
theorem ok063_0084 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0084 = true := by decide +kernel

def job063_0085 : Job table063 :=
  ⟨Adaptive.basis0090, some columns063_030, values063% Adaptive.basis0090, 0, (0,0,1), 87647505845426513428623228, 1980, [(slice063_001_0, false)]⟩
theorem ok063_0085 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0085 = true := by decide +kernel

def job063_0086 : Job table063 :=
  ⟨Adaptive.basis0091, some columns063_030, values063% Adaptive.basis0091, 0, (0,0,1), 91119341630949066262610761, 1981, [(slice063_001_0, false)]⟩
theorem ok063_0086 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0086 = true := by decide +kernel

def job063_0087 : Job table063 :=
  ⟨radial0044, some columns063_031, values063% radial0044, 0, (0,0,1), 81687803128312398467224490, 1982, [(slice063_001_0, false)]⟩
theorem ok063_0087 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0087 = true := by decide +kernel

def job063_0088 : Job table063 :=
  ⟨radial0045, some columns063_031, values063% radial0045, 0, (0,0,1), 91885979581811146990958924, 1983, [(slice063_001_0, false)]⟩
theorem ok063_0088 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0088 = true := by decide +kernel

def job063_0089 : Job table063 :=
  ⟨Adaptive.basis0608, some columns063_031, values063% Adaptive.basis0608, 0, (0,0,1), 99442888784165865613231543, 1984, [(slice063_001_0, false)]⟩
theorem ok063_0089 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0089 = true := by decide +kernel


end Stage7C.Sign
