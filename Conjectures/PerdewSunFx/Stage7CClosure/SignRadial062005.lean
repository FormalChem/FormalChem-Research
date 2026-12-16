import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.SignColumns062002
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0030 : Job table062 :=
  ⟨Adaptive.basis0367, some columns062_010, values062% Adaptive.basis0367, 0, (0,0,1), 89833875763018358339953642, 1927, [(slice062_000_0, false)]⟩
theorem ok062_0030 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0030 = true := by decide +kernel

def job062_0031 : Job table062 :=
  ⟨Adaptive.basis0368, some columns062_011, values062% Adaptive.basis0368, 0, (0,0,1), 72992736971343142953804685, 1928, [(slice062_000_0, false)]⟩
theorem ok062_0031 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0031 = true := by decide +kernel

def job062_0032 : Job table062 :=
  ⟨Adaptive.basis0237, some columns062_011, values062% Adaptive.basis0237, 0, (0,0,1), 76722567405853053560409019, 1929, [(slice062_000_0, false)]⟩
theorem ok062_0032 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0032 = true := by decide +kernel

def job062_0033 : Job table062 :=
  ⟨Adaptive.basis0238, some columns062_011, values062% Adaptive.basis0238, 0, (0,0,1), 77716028605445010137061446, 1930, [(slice062_000_0, false)]⟩
theorem ok062_0033 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0033 = true := by decide +kernel

def job062_0034 : Job table062 :=
  ⟨Adaptive.basis0239, some columns062_011, values062% Adaptive.basis0239, 0, (0,0,1), 77037901517389853720924189, 1931, [(slice062_000_0, false)]⟩
theorem ok062_0034 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0034 = true := by decide +kernel

def job062_0035 : Job table062 :=
  ⟨Adaptive.basis0240, some columns062_011, values062% Adaptive.basis0240, 0, (0,0,1), 78314614849407813088629255, 1932, [(slice062_000_0, false)]⟩
theorem ok062_0035 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0035 = true := by decide +kernel


end Stage7C.Sign
