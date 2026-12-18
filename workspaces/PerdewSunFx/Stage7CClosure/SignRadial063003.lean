import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignBasis008
import Stage7CClosure.SignColumns063001
import Stage7CClosure.SignColumns063002
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0018 : Job table063 :=
  ⟨Adaptive.basis0584, some columns063_004, values063% Adaptive.basis0584, 0, (0,0,1), 4162308029244662795097973582, 1898, [(slice063_001_0, true)]⟩
theorem ok063_0018 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0018 = true := by decide +kernel

def job063_0019 : Job table063 :=
  ⟨radial0023, some columns063_004, values063% radial0023, 0, (0,0,1), 1423266447832093984133919304, 1900, [(slice063_001_0, true)]⟩
theorem ok063_0019 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0019 = true := by decide +kernel

def job063_0020 : Job table063 :=
  ⟨radial0024, some columns063_005, values063% radial0024, 0, (0,0,1), 1369162132768727915826423643, 1906, [(slice063_001_0, false)]⟩
theorem ok063_0020 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0020 = true := by decide +kernel

def job063_0021 : Job table063 :=
  ⟨Adaptive.basis0585, some columns063_006, values063% Adaptive.basis0585, 0, (0,0,1), 325132591520815707422246582, 1910, [(slice063_001_0, false)]⟩
theorem ok063_0021 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0021 = true := by decide +kernel

def job063_0022 : Job table063 :=
  ⟨radial0048, some columns063_007, values063% radial0048, 0, (0,0,1), 993793963514614039214602698, 1915, [(slice063_001_0, false)]⟩
theorem ok063_0022 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0022 = true := by decide +kernel

def job063_0023 : Job table063 :=
  ⟨radial0049, some columns063_008, values063% radial0049, 0, (0,0,1), 464331619892760511130139157, 1917, [(slice063_001_0, false)]⟩
theorem ok063_0023 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0023 = true := by decide +kernel


end Stage7C.Sign
