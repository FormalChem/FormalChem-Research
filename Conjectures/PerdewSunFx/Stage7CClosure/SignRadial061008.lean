import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignColumns061004
import Stage7CClosure.SignColumns061005
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0048 : Job table061 :=
  ⟨radial0027, some columns061_019, values061% radial0027, 0, (0,0,1), 88502351480316100950745304, 1950, [(slice061_000_0, false)]⟩
theorem ok061_0048 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0048 = true := by decide +kernel

def job061_0049 : Job table061 :=
  ⟨radial0028, some columns061_020, values061% radial0028, 0, (0,0,1), 99598961406966913689680615, 1951, [(slice061_000_0, false)]⟩
theorem ok061_0049 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0049 = true := by decide +kernel

def job061_0050 : Job table061 :=
  ⟨Adaptive.basis0269, some columns061_020, values061% Adaptive.basis0269, 0, (0,0,1), 99455286503844515661090741, 1953, [(slice061_000_0, false)]⟩
theorem ok061_0050 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0050 = true := by decide +kernel

def job061_0051 : Job table061 :=
  ⟨radial0029, some columns061_021, values061% radial0029, 0, (0,0,1), 92784053527899941691501130, 1954, [(slice061_000_0, false)]⟩
theorem ok061_0051 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0051 = true := by decide +kernel

def job061_0052 : Job table061 :=
  ⟨Adaptive.basis0154, some columns061_021, values061% Adaptive.basis0154, 0, (0,0,1), 89190661393882808021800387, 1955, [(slice061_000_0, false)]⟩
theorem ok061_0052 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0052 = true := by decide +kernel

def job061_0053 : Job table061 :=
  ⟨radial0030, some columns061_022, values061% radial0030, 0, (0,0,1), 53639420009573387073793853, 1957, [(slice061_000_0, false)]⟩
theorem ok061_0053 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0053 = true := by decide +kernel


end Stage7C.Sign
