import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignColumns061007
import Stage7CClosure.SignColumns061008
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0072 : Job table061 :=
  ⟨radial0014, some columns061_029, values061% radial0014, 0, (0,0,1), 47207983647719674493022438, 1980, [(slice061_000_0, false)]⟩
theorem ok061_0072 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0072 = true := by decide +kernel

def job061_0073 : Job table061 :=
  ⟨radial0015, some columns061_030, values061% radial0015, 0, (0,0,1), 36481755679442928765842836, 1982, [(slice061_000_0, false)]⟩
theorem ok061_0073 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0073 = true := by decide +kernel

def job061_0074 : Job table061 :=
  ⟨Adaptive.basis0451, some columns061_030, values061% Adaptive.basis0451, 0, (0,0,1), 67507529182834899418942388, 1984, [(slice061_000_0, false)]⟩
theorem ok061_0074 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0074 = true := by decide +kernel

def job061_0075 : Job table061 :=
  ⟨Adaptive.basis0452, some columns061_030, values061% Adaptive.basis0452, 0, (0,0,1), 78127861179863833202935102, 1985, [(slice061_000_0, false)]⟩
theorem ok061_0075 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0075 = true := by decide +kernel

def job061_0076 : Job table061 :=
  ⟨Adaptive.basis0453, some columns061_031, values061% Adaptive.basis0453, 0, (0,0,1), 76063186437986587243229847, 1987, [(slice061_000_0, false)]⟩
theorem ok061_0076 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0076 = true := by decide +kernel

def job061_0077 : Job table061 :=
  ⟨Adaptive.basis0454, some columns061_032, values061% Adaptive.basis0454, 0, (0,0,1), 94524780249270436347473220, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0077 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0077 = true := by decide +kernel


end Stage7C.Sign
