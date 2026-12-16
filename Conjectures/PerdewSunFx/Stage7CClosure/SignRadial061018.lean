import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0108 : Job table061 :=
  ⟨Adaptive.basis0221, some columns061_000, values061% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice061_000_0, false)]⟩
theorem ok061_0108 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0108 = true := by decide +kernel

def job061_0109 : Job table061 :=
  ⟨Adaptive.basis0345, some columns061_000, values061% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice061_000_0, false)]⟩
theorem ok061_0109 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0109 = true := by decide +kernel

def job061_0110 : Job table061 :=
  ⟨Adaptive.basis0491, some columns061_000, values061% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice061_000_0, false)]⟩
theorem ok061_0110 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0110 = true := by decide +kernel

def job061_0111 : Job table061 :=
  ⟨Adaptive.basis0222, some columns061_000, values061% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice061_000_0, false)]⟩
theorem ok061_0111 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0111 = true := by decide +kernel

def job061_0112 : Job table061 :=
  ⟨Adaptive.basis0132, some columns061_000, values061% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice061_000_0, false)]⟩
theorem ok061_0112 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0112 = true := by decide +kernel

def job061_0113 : Job table061 :=
  ⟨Adaptive.basis0133, some columns061_000, values061% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice061_000_0, false)]⟩
theorem ok061_0113 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0113 = true := by decide +kernel


end Stage7C.Sign
