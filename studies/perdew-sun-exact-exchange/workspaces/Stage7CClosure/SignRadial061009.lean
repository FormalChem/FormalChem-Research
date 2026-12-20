import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.SignColumns061005
import Stage7CClosure.SignColumns061006
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0054 : Job table061 :=
  ⟨Adaptive.basis0058, some columns061_023, values061% Adaptive.basis0058, 0, (0,0,1), 64395159635344313127609333, 1958, [(slice061_000_0, false)]⟩
theorem ok061_0054 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0054 = true := by decide +kernel

def job061_0055 : Job table061 :=
  ⟨Adaptive.basis0059, some columns061_023, values061% Adaptive.basis0059, 0, (0,0,1), 74424798011936228992820485, 1959, [(slice061_000_0, false)]⟩
theorem ok061_0055 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0055 = true := by decide +kernel

def job061_0056 : Job table061 :=
  ⟨Adaptive.basis0060, some columns061_024, values061% Adaptive.basis0060, 0, (0,0,1), 80998424427144450327689918, 1960, [(slice061_000_0, false)]⟩
theorem ok061_0056 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0056 = true := by decide +kernel

def job061_0057 : Job table061 :=
  ⟨Adaptive.basis0061, some columns061_024, values061% Adaptive.basis0061, 0, (0,0,1), 81187439480371417291225954, 1962, [(slice061_000_0, false)]⟩
theorem ok061_0057 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0057 = true := by decide +kernel

def job061_0058 : Job table061 :=
  ⟨Adaptive.basis0062, some columns061_025, values061% Adaptive.basis0062, 0, (0,0,1), 73168729167365563610309991, 1963, [(slice061_000_0, false)]⟩
theorem ok061_0058 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0058 = true := by decide +kernel

def job061_0059 : Job table061 :=
  ⟨Adaptive.basis0063, some columns061_025, values061% Adaptive.basis0063, 0, (0,0,1), 74647219895338197823935669, 1964, [(slice061_000_0, false)]⟩
theorem ok061_0059 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0059 = true := by decide +kernel


end Stage7C.Sign
