import Stage7CClosure.AdaptiveBasis054
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.SignColumns061008
import Stage7CClosure.SignColumns061009
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0078 : Job table061 :=
  ⟨Adaptive.basis0325, some columns061_033, values061% Adaptive.basis0325, 0, (0,0,1), 44973793206272305319602197, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0078 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0078 = true := by decide +kernel

def job061_0079 : Job table061 :=
  ⟨Adaptive.basis0326, some columns061_034, values061% Adaptive.basis0326, 0, (0,0,1), 68548707931582288248414861, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0079 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0079 = true := by decide +kernel

def job061_0080 : Job table061 :=
  ⟨Adaptive.basis0457, some columns061_035, values061% Adaptive.basis0457, 0, (0,0,1), 72852017943482650371521333, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0080 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0080 = true := by decide +kernel

def job061_0081 : Job table061 :=
  ⟨Adaptive.basis0458, some columns061_036, values061% Adaptive.basis0458, 0, (0,0,1), 71069647763602738957137611, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0081 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0081 = true := by decide +kernel

def job061_0082 : Job table061 :=
  ⟨Adaptive.basis0459, some columns061_037, values061% Adaptive.basis0459, 0, (0,0,1), 69021494512373236556359738, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0082 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0082 = true := by decide +kernel

def job061_0083 : Job table061 :=
  ⟨Adaptive.basis0460, some columns061_038, values061% Adaptive.basis0460, 0, (0,0,1), 66201835267675311275993884, 1988, [(slice061_000_0, false)]⟩
theorem ok061_0083 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0083 = true := by decide +kernel


end Stage7C.Sign
