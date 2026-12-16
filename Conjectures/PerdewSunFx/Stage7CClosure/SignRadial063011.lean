import Stage7CClosure.AdaptiveBasis028
import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignColumns063006
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0066 : Job table063 :=
  ⟨radial0053, some columns063_026, values063% radial0053, 0, (0,0,1), 9247393851682670563346299, 1963, [(slice063_001_0, false)]⟩
theorem ok063_0066 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0066 = true := by decide +kernel

def job063_0067 : Job table063 :=
  ⟨radial0054, some columns063_026, values063% radial0054, 0, (0,0,1), 8180133802623355513598100, 1964, [(slice063_001_0, false)]⟩
theorem ok063_0067 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0067 = true := by decide +kernel

def job063_0068 : Job table063 :=
  ⟨Adaptive.basis0169, some columns063_027, values063% Adaptive.basis0169, 0, (0,0,1), 85834975595127345125643672, 1965, [(slice063_001_0, false)]⟩
theorem ok063_0068 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0068 = true := by decide +kernel

def job063_0069 : Job table063 :=
  ⟨Adaptive.basis0170, some columns063_027, values063% Adaptive.basis0170, 0, (0,0,1), 89490256976090399578119075, 1966, [(slice063_001_0, false)]⟩
theorem ok063_0069 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0069 = true := by decide +kernel

def job063_0070 : Job table063 :=
  ⟨Adaptive.basis0171, some columns063_027, values063% Adaptive.basis0171, 0, (0,0,1), 93348004048535017142997428, 1966, [(slice063_001_0, false)]⟩
theorem ok063_0070 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0070 = true := by decide +kernel

def job063_0071 : Job table063 :=
  ⟨Adaptive.basis0172, some columns063_027, values063% Adaptive.basis0172, 0, (0,0,1), 96369586316250062508611769, 1967, [(slice063_001_0, false)]⟩
theorem ok063_0071 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0071 = true := by decide +kernel


end Stage7C.Sign
