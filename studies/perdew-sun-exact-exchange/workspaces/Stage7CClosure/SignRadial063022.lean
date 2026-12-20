import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0132 : Job table063 :=
  ⟨Adaptive.basis0132, some columns063_000, values063% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice063_001_0, false)]⟩
theorem ok063_0132 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0132 = true := by decide +kernel

def job063_0133 : Job table063 :=
  ⟨Adaptive.basis0133, some columns063_000, values063% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice063_001_0, false)]⟩
theorem ok063_0133 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0133 = true := by decide +kernel

def job063_0134 : Job table063 :=
  ⟨Adaptive.basis0346, some columns063_000, values063% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice063_001_0, false)]⟩
theorem ok063_0134 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0134 = true := by decide +kernel

def job063_0135 : Job table063 :=
  ⟨Adaptive.basis0134, some columns063_000, values063% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice063_001_0, false)]⟩
theorem ok063_0135 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0135 = true := by decide +kernel

def job063_0136 : Job table063 :=
  ⟨Adaptive.basis0135, some columns063_000, values063% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice063_001_0, false)]⟩
theorem ok063_0136 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0136 = true := by decide +kernel

def job063_0137 : Job table063 :=
  ⟨Adaptive.basis0492, some columns063_000, values063% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice063_001_0, false)]⟩
theorem ok063_0137 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0137 = true := by decide +kernel


end Stage7C.Sign
