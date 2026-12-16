import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0114 : Job table061 :=
  ⟨Adaptive.basis0346, some columns061_000, values061% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice061_000_0, false)]⟩
theorem ok061_0114 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0114 = true := by decide +kernel

def job061_0115 : Job table061 :=
  ⟨Adaptive.basis0134, some columns061_000, values061% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice061_000_0, false)]⟩
theorem ok061_0115 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0115 = true := by decide +kernel

def job061_0116 : Job table061 :=
  ⟨Adaptive.basis0135, some columns061_000, values061% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice061_000_0, false)]⟩
theorem ok061_0116 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0116 = true := by decide +kernel

def job061_0117 : Job table061 :=
  ⟨Adaptive.basis0492, some columns061_000, values061% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice061_000_0, false)]⟩
theorem ok061_0117 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0117 = true := by decide +kernel

def job061_0118 : Job table061 :=
  ⟨Adaptive.basis0136, some columns061_000, values061% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice061_000_0, false)]⟩
theorem ok061_0118 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0118 = true := by decide +kernel

def job061_0119 : Job table061 :=
  ⟨Adaptive.basis0137, some columns061_000, values061% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice061_000_0, false)]⟩
theorem ok061_0119 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0119 = true := by decide +kernel


end Stage7C.Sign
