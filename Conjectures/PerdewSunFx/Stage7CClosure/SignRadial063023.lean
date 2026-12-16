import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0138 : Job table063 :=
  ⟨Adaptive.basis0136, some columns063_000, values063% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice063_001_0, false)]⟩
theorem ok063_0138 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0138 = true := by decide +kernel

def job063_0139 : Job table063 :=
  ⟨Adaptive.basis0137, some columns063_000, values063% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice063_001_0, false)]⟩
theorem ok063_0139 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0139 = true := by decide +kernel

def job063_0140 : Job table063 :=
  ⟨Adaptive.basis0138, some columns063_000, values063% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice063_001_0, false)]⟩
theorem ok063_0140 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0140 = true := by decide +kernel

def job063_0141 : Job table063 :=
  ⟨Adaptive.basis0347, some columns063_000, values063% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice063_001_0, false)]⟩
theorem ok063_0141 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0141 = true := by decide +kernel

def job063_0142 : Job table063 :=
  ⟨Adaptive.basis0139, some columns063_000, values063% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice063_001_0, false)]⟩
theorem ok063_0142 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0142 = true := by decide +kernel

def job063_0143 : Job table063 :=
  ⟨Adaptive.basis0026, some columns063_000, values063% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice063_001_0, false)]⟩
theorem ok063_0143 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0143 = true := by decide +kernel


end Stage7C.Sign
