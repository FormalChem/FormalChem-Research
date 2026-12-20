import Stage7CClosure.AdaptiveBasis046
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignColumns063006
import Stage7CClosure.SignColumns063007
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0072 : Job table063 :=
  ⟨Adaptive.basis0276, some columns063_027, values063% Adaptive.basis0276, 0, (0,0,1), 98968253827882503389133774, 1967, [(slice063_001_0, false)]⟩
theorem ok063_0072 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0072 = true := by decide +kernel

def job063_0073 : Job table063 :=
  ⟨Adaptive.basis0277, some columns063_027, values063% Adaptive.basis0277, 0, (0,0,1), 100996650124165038461835924, 1968, [(slice063_001_0, false)]⟩
theorem ok063_0073 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0073 = true := by decide +kernel

def job063_0074 : Job table063 :=
  ⟨radial0032, some columns063_028, values063% radial0032, 0, (0,0,1), 45437682470804467617669541, 1969, [(slice063_001_0, false)]⟩
theorem ok063_0074 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0074 = true := by decide +kernel

def job063_0075 : Job table063 :=
  ⟨radial0033, some columns063_028, values063% radial0033, 0, (0,0,1), 48176711503723284761914897, 1970, [(slice063_001_0, false)]⟩
theorem ok063_0075 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0075 = true := by decide +kernel

def job063_0076 : Job table063 :=
  ⟨radial0034, some columns063_028, values063% radial0034, 0, (0,0,1), 50620538383600916372653318, 1971, [(slice063_001_0, false)]⟩
theorem ok063_0076 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0076 = true := by decide +kernel

def job063_0077 : Job table063 :=
  ⟨radial0035, some columns063_029, values063% radial0035, 0, (0,0,1), 24553017622374482931693337, 1972, [(slice063_001_0, false)]⟩
theorem ok063_0077 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0077 = true := by decide +kernel


end Stage7C.Sign
