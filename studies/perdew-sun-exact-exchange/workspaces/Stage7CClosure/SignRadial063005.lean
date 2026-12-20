import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis106
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns063002
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0030 : Job table063 :=
  ⟨Adaptive.basis0641, some columns063_010, values063% Adaptive.basis0641, 0, (0,0,1), 75423264715142763693414270, 1925, [(slice063_001_0, false)]⟩
theorem ok063_0030 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0030 = true := by decide +kernel

def job063_0031 : Job table063 :=
  ⟨radial0025, some columns063_010, values063% radial0025, 0, (0,0,1), 72979847029309987411592587, 1926, [(slice063_001_0, false)]⟩
theorem ok063_0031 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0031 = true := by decide +kernel

def job063_0032 : Job table063 :=
  ⟨Adaptive.basis0367, some columns063_010, values063% Adaptive.basis0367, 0, (0,0,1), 69007819737096199161044282, 1927, [(slice063_001_0, false)]⟩
theorem ok063_0032 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0032 = true := by decide +kernel

def job063_0033 : Job table063 :=
  ⟨Adaptive.basis0368, some columns063_011, values063% Adaptive.basis0368, 0, (0,0,1), 47958351092053272675235844, 1928, [(slice063_001_0, false)]⟩
theorem ok063_0033 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0033 = true := by decide +kernel

def job063_0034 : Job table063 :=
  ⟨Adaptive.basis0237, some columns063_011, values063% Adaptive.basis0237, 0, (0,0,1), 54574368272904489154723597, 1929, [(slice063_001_0, false)]⟩
theorem ok063_0034 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0034 = true := by decide +kernel

def job063_0035 : Job table063 :=
  ⟨Adaptive.basis0238, some columns063_011, values063% Adaptive.basis0238, 0, (0,0,1), 57195521303411015639146619, 1930, [(slice063_001_0, false)]⟩
theorem ok063_0035 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0035 = true := by decide +kernel


end Stage7C.Sign
