import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.AdaptiveBasis067
import Stage7CClosure.SignColumns064004
import Stage7CClosure.SignColumns064005
import Stage7CClosure.SignWindows064001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job064_0078 : Job table064 :=
  ⟨Adaptive.basis0264, some columns064_019, values064% Adaptive.basis0264, 0, (0,0,1), 85207670338418179173837415, 1949, [(slice064_001_0, false)]⟩
theorem ok064_0078 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0078 = true := by decide +kernel

def job064_0079 : Job table064 :=
  ⟨Adaptive.basis0265, some columns064_019, values064% Adaptive.basis0265, 0, (0,0,1), 91846739134771346857617429, 1950, [(slice064_001_0, false)]⟩
theorem ok064_0079 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0079 = true := by decide +kernel

def job064_0080 : Job table064 :=
  ⟨Adaptive.basis0266, some columns064_019, values064% Adaptive.basis0266, 0, (0,0,1), 97179804388296692905177250, 1951, [(slice064_001_0, false)]⟩
theorem ok064_0080 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0080 = true := by decide +kernel

def job064_0081 : Job table064 :=
  ⟨Adaptive.basis0267, some columns064_020, values064% Adaptive.basis0267, 0, (0,0,1), 99607294802522918899136794, 1951, [(slice064_001_0, false)]⟩
theorem ok064_0081 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0081 = true := by decide +kernel

def job064_0082 : Job table064 :=
  ⟨Adaptive.basis0268, some columns064_020, values064% Adaptive.basis0268, 0, (0,0,1), 103227872240944205685130508, 1952, [(slice064_001_0, false)]⟩
theorem ok064_0082 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0082 = true := by decide +kernel

def job064_0083 : Job table064 :=
  ⟨Adaptive.basis0403, some columns064_020, values064% Adaptive.basis0403, 0, (0,0,1), 102346856841731664179373226, 1953, [(slice064_001_0, false)]⟩
theorem ok064_0083 : run table064 95315916281760796927938610715426816 118681252145167521256325844196917248 0 job064_0083 = true := by decide +kernel


end Stage7C.Sign
