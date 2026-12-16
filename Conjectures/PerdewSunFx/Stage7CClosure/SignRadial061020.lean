import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0120 : Job table061 :=
  ⟨Adaptive.basis0138, some columns061_000, values061% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice061_000_0, false)]⟩
theorem ok061_0120 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0120 = true := by decide +kernel

def job061_0121 : Job table061 :=
  ⟨Adaptive.basis0347, some columns061_000, values061% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice061_000_0, false)]⟩
theorem ok061_0121 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0121 = true := by decide +kernel

def job061_0122 : Job table061 :=
  ⟨Adaptive.basis0139, some columns061_000, values061% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice061_000_0, false)]⟩
theorem ok061_0122 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0122 = true := by decide +kernel

def job061_0123 : Job table061 :=
  ⟨Adaptive.basis0026, some columns061_000, values061% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice061_000_0, false)]⟩
theorem ok061_0123 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0123 = true := by decide +kernel

def part061_0124 : Part table061 := (139810112, 0, (0,0,1), .inr [(slice061_000_0, false)])
theorem ok061_0124 : check table061 56373689842749589713959888246276096 69354431989086658785286129069326336 134217728 0 part061_0124 = true := by decide +kernel

def part061_0125 : Part table061 := (181753152, 0, (0,0,1), .inr [(slice061_000_0, false)])
theorem ok061_0125 : check table061 56373689842749589713959888246276096 69354431989086658785286129069326336 139810112 0 part061_0125 = true := by decide +kernel


end Stage7C.Sign
