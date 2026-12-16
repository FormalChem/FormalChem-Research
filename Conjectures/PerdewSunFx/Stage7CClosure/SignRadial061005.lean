import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.AdaptiveBasis061
import Stage7CClosure.AdaptiveBasis106
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns061002
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0030 : Job table061 :=
  ⟨Adaptive.basis0641, some columns061_010, values061% Adaptive.basis0641, 0, (0,0,1), 115146240110819074686507305, 1925, [(slice061_000_0, true)]⟩
theorem ok061_0030 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0030 = true := by decide +kernel

def job061_0031 : Job table061 :=
  ⟨radial0025, some columns061_010, values061% radial0025, 0, (0,0,1), 113383606573009849076176267, 1926, [(slice061_000_0, true)]⟩
theorem ok061_0031 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0031 = true := by decide +kernel

def job061_0032 : Job table061 :=
  ⟨Adaptive.basis0367, some columns061_010, values061% Adaptive.basis0367, 0, (0,0,1), 110109847363242959258884665, 1927, [(slice061_000_0, true)]⟩
theorem ok061_0032 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0032 = true := by decide +kernel

def job061_0033 : Job table061 :=
  ⟨Adaptive.basis0368, some columns061_011, values061% Adaptive.basis0368, 0, (0,0,1), 97659518134254166857740943, 1928, [(slice061_000_0, true)]⟩
theorem ok061_0033 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0033 = true := by decide +kernel

def job061_0034 : Job table061 :=
  ⟨Adaptive.basis0237, some columns061_011, values061% Adaptive.basis0237, 0, (0,0,1), 98665812295834372537224177, 1929, [(slice061_000_0, false)]⟩
theorem ok061_0034 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0034 = true := by decide +kernel

def job061_0035 : Job table061 :=
  ⟨Adaptive.basis0238, some columns061_011, values061% Adaptive.basis0238, 0, (0,0,1), 98091980537400679826695846, 1930, [(slice061_000_0, false)]⟩
theorem ok061_0035 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0035 = true := by decide +kernel


end Stage7C.Sign
