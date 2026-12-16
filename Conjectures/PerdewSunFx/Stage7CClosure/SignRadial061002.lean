import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0012 : Job table061 :=
  ⟨Adaptive.basis0009, some columns061_000, values061% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice061_000_0, false)]⟩
theorem ok061_0012 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0012 = true := by decide +kernel

def job061_0013 : Job table061 :=
  ⟨radial0000, some columns061_001, values061% radial0000, 0, (0,0,1), 163436337665239028117989734804, 1435, [(slice061_000_0, false)]⟩
theorem ok061_0013 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0013 = true := by decide +kernel

def job061_0014 : Job table061 :=
  ⟨Adaptive.basis0010, some columns061_001, values061% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice061_000_0, false)]⟩
theorem ok061_0014 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0014 = true := by decide +kernel

def job061_0015 : Job table061 :=
  ⟨Adaptive.basis0011, some columns061_002, values061% Adaptive.basis0011, 0, (0,0,1), 516284361755883561719075293368, 1761, [(slice061_000_0, true)]⟩
theorem ok061_0015 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0015 = true := by decide +kernel

def job061_0016 : Job table061 :=
  ⟨Adaptive.basis0012, some columns061_003, values061% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice061_000_0, false)]⟩
theorem ok061_0016 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0016 = true := by decide +kernel

def job061_0017 : Job table061 :=
  ⟨Adaptive.basis0496, some columns061_003, values061% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice061_000_0, false)]⟩
theorem ok061_0017 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0017 = true := by decide +kernel


end Stage7C.Sign
