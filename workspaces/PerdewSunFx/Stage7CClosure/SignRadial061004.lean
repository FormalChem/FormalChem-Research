import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis058
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignColumns061001
import Stage7CClosure.SignColumns061002
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0024 : Job table061 :=
  ⟨Adaptive.basis0586, some columns061_007, values061% Adaptive.basis0586, 0, (0,0,1), 579063209550904337314910756, 1915, [(slice061_000_0, false)]⟩
theorem ok061_0024 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0024 = true := by decide +kernel

def job061_0025 : Job table061 :=
  ⟨Adaptive.basis0042, some columns061_008, values061% Adaptive.basis0042, 0, (0,0,1), 183632894357077064130832581, 1919, [(slice061_000_0, false)]⟩
theorem ok061_0025 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0025 = true := by decide +kernel

def job061_0026 : Job table061 :=
  ⟨Adaptive.basis0351, some columns061_008, values061% Adaptive.basis0351, 0, (0,0,1), 108175606568895509579123534, 1921, [(slice061_000_0, true)]⟩
theorem ok061_0026 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0026 = true := by decide +kernel

def job061_0027 : Job table061 :=
  ⟨Adaptive.basis0352, some columns061_008, values061% Adaptive.basis0352, 0, (0,0,1), 96671773631328239308812410, 1922, [(slice061_000_0, true)]⟩
theorem ok061_0027 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0027 = true := by decide +kernel

def job061_0028 : Job table061 :=
  ⟨Adaptive.basis0141, some columns061_009, values061% Adaptive.basis0141, 0, (0,0,1), 83113822988123395569393045, 1923, [(slice061_000_0, true)]⟩
theorem ok061_0028 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0028 = true := by decide +kernel

def job061_0029 : Job table061 :=
  ⟨Adaptive.basis0142, some columns061_009, values061% Adaptive.basis0142, 0, (0,0,1), 93869783133912976015947815, 1924, [(slice061_000_0, true)]⟩
theorem ok061_0029 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0029 = true := by decide +kernel


end Stage7C.Sign
