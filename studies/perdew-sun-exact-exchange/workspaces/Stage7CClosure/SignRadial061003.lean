import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignColumns061001
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0018 : Job table061 :=
  ⟨radial0021, some columns061_003, values061% radial0021, 0, (0,0,1), 9177971875150912755551942275, 1889, [(slice061_000_0, false)]⟩
theorem ok061_0018 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0018 = true := by decide +kernel

def job061_0019 : Job table061 :=
  ⟨radial0022, some columns061_003, values061% radial0022, 0, (0,0,1), 5521621320474601601512396777, 1892, [(slice061_000_0, false)]⟩
theorem ok061_0019 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0019 = true := by decide +kernel

def job061_0020 : Job table061 :=
  ⟨Adaptive.basis0227, some columns061_004, values061% Adaptive.basis0227, 0, (0,0,1), 1313454868576748020012971482, 1895, [(slice061_000_0, true)]⟩
theorem ok061_0020 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0020 = true := by decide +kernel

def job061_0021 : Job table061 :=
  ⟨radial0023, some columns061_004, values061% radial0023, 0, (0,0,1), 2814065673435382608103583652, 1900, [(slice061_000_0, true)]⟩
theorem ok061_0021 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0021 = true := by decide +kernel

def job061_0022 : Job table061 :=
  ⟨radial0024, some columns061_005, values061% radial0024, 0, (0,0,1), 2221877871950510438302166717, 1906, [(slice061_000_0, false)]⟩
theorem ok061_0022 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0022 = true := by decide +kernel

def job061_0023 : Job table061 :=
  ⟨Adaptive.basis0585, some columns061_006, values061% Adaptive.basis0585, 0, (0,0,1), 1376296128065276018665487510, 1910, [(slice061_000_0, false)]⟩
theorem ok061_0023 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0023 = true := by decide +kernel


end Stage7C.Sign
