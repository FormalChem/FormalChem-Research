import Stage7CClosure.AdaptiveBasis107
import Stage7CClosure.SignBasis002
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns061007
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0066 : Job table061 :=
  ⟨radial0035, some columns061_028, values061% radial0035, 0, (0,0,1), 85087471484276650799102655, 1972, [(slice061_000_0, false)]⟩
theorem ok061_0066 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0066 = true := by decide +kernel

def job061_0067 : Job table061 :=
  ⟨radial0036, some columns061_028, values061% radial0036, 0, (0,0,1), 94768554976644346867127638, 1973, [(slice061_000_0, false)]⟩
theorem ok061_0067 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0067 = true := by decide +kernel

def job061_0068 : Job table061 :=
  ⟨radial0037, some columns061_028, values061% radial0037, 0, (0,0,1), 100663814628604795701015297, 1974, [(slice061_000_0, false)]⟩
theorem ok061_0068 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0068 = true := by decide +kernel

def job061_0069 : Job table061 :=
  ⟨Adaptive.basis0647, some columns061_028, values061% Adaptive.basis0647, 0, (0,0,1), 101703870834684354266729465, 1975, [(slice061_000_0, false)]⟩
theorem ok061_0069 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0069 = true := by decide +kernel

def job061_0070 : Job table061 :=
  ⟨radial0012, some columns061_028, values061% radial0012, 0, (0,0,1), 15404765174317488267648403, 1976, [(slice061_000_0, false)]⟩
theorem ok061_0070 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0070 = true := by decide +kernel

def job061_0071 : Job table061 :=
  ⟨radial0013, some columns061_029, values061% radial0013, 0, (0,0,1), 8114928278824203631921556, 1978, [(slice061_000_0, false)]⟩
theorem ok061_0071 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0071 = true := by decide +kernel


end Stage7C.Sign
