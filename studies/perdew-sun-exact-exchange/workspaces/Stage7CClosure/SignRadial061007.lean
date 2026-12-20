import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.SignColumns061003
import Stage7CClosure.SignColumns061004
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0042 : Job table061 :=
  ⟨Adaptive.basis0051, some columns061_015, values061% Adaptive.basis0051, 0, (0,0,1), 81965226164016216346630887, 1941, [(slice061_000_0, false)]⟩
theorem ok061_0042 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0042 = true := by decide +kernel

def job061_0043 : Job table061 :=
  ⟨Adaptive.basis0052, some columns061_016, values061% Adaptive.basis0052, 0, (0,0,1), 84964757565252802473578455, 1942, [(slice061_000_0, false)]⟩
theorem ok061_0043 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0043 = true := by decide +kernel

def job061_0044 : Job table061 :=
  ⟨Adaptive.basis0150, some columns061_016, values061% Adaptive.basis0150, 0, (0,0,1), 74239351324083955495580245, 1944, [(slice061_000_0, false)]⟩
theorem ok061_0044 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0044 = true := by decide +kernel

def job061_0045 : Job table061 :=
  ⟨Adaptive.basis0151, some columns061_017, values061% Adaptive.basis0151, 0, (0,0,1), 73590110343392295663699542, 1946, [(slice061_000_0, false)]⟩
theorem ok061_0045 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0045 = true := by decide +kernel

def job061_0046 : Job table061 :=
  ⟨Adaptive.basis0152, some columns061_018, values061% Adaptive.basis0152, 0, (0,0,1), 63660620856989600076731361, 1947, [(slice061_000_0, false)]⟩
theorem ok061_0046 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0046 = true := by decide +kernel

def job061_0047 : Job table061 :=
  ⟨Adaptive.basis0153, some columns061_019, values061% Adaptive.basis0153, 0, (0,0,1), 74193842959053530480486393, 1948, [(slice061_000_0, false)]⟩
theorem ok061_0047 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0047 = true := by decide +kernel


end Stage7C.Sign
