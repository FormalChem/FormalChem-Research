import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis041
import Stage7CClosure.AdaptiveBasis042
import Stage7CClosure.SignColumns063003
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0042 : Job table063 :=
  ⟨Adaptive.basis0147, some columns063_014, values063% Adaptive.basis0147, 0, (0,0,1), 71377785412311285206818450, 1936, [(slice063_001_0, false)]⟩
theorem ok063_0042 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0042 = true := by decide +kernel

def job063_0043 : Job table063 :=
  ⟨Adaptive.basis0148, some columns063_014, values063% Adaptive.basis0148, 0, (0,0,1), 80356077078911334636120611, 1937, [(slice063_001_0, false)]⟩
theorem ok063_0043 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0043 = true := by decide +kernel

def job063_0044 : Job table063 :=
  ⟨Adaptive.basis0249, some columns063_014, values063% Adaptive.basis0249, 0, (0,0,1), 87284156344242966295675367, 1938, [(slice063_001_0, false)]⟩
theorem ok063_0044 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0044 = true := by decide +kernel

def job063_0045 : Job table063 :=
  ⟨Adaptive.basis0250, some columns063_014, values063% Adaptive.basis0250, 0, (0,0,1), 92388938666686508925203841, 1939, [(slice063_001_0, false)]⟩
theorem ok063_0045 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0045 = true := by decide +kernel

def job063_0046 : Job table063 :=
  ⟨Adaptive.basis0251, some columns063_014, values063% Adaptive.basis0251, 0, (0,0,1), 97039041921027826833839021, 1939, [(slice063_001_0, false)]⟩
theorem ok063_0046 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0046 = true := by decide +kernel

def job063_0047 : Job table063 :=
  ⟨Adaptive.basis0252, some columns063_015, values063% Adaptive.basis0252, 0, (0,0,1), 101123230584758831052254009, 1940, [(slice063_001_0, false)]⟩
theorem ok063_0047 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0047 = true := by decide +kernel


end Stage7C.Sign
