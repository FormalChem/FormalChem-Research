import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns068000
import Stage7CClosure.SignWindows068000
import Stage7CClosure.SignWindows068002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job068_0186 : Job table068 :=
  ⟨Adaptive.basis0137, some columns068_000, values068% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0186 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0186 = true := by decide +kernel

def job068_0187 : Job table068 :=
  ⟨Adaptive.basis0138, some columns068_000, values068% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0187 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0187 = true := by decide +kernel

def job068_0188 : Job table068 :=
  ⟨Adaptive.basis0347, some columns068_000, values068% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0188 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0188 = true := by decide +kernel

def job068_0189 : Job table068 :=
  ⟨Adaptive.basis0139, some columns068_000, values068% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0189 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0189 = true := by decide +kernel

def job068_0190 : Job table068 :=
  ⟨Adaptive.basis0026, some columns068_000, values068% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice068_000_1, false), (slice068_002_0, false)]⟩
theorem ok068_0190 : run table068 212142595598794418569874778122878976 264065564184142694855179741415079936 0 job068_0190 = true := by decide +kernel

def part068_0191 : Part table068 := (139810112, 0, (0,0,1), .inr [(slice068_000_1, false), (slice068_002_2, false)])
theorem ok068_0191 : check table068 212142595598794418569874778122878976 264065564184142694855179741415079936 134217728 0 part068_0191 = true := by decide +kernel


end Stage7C.Sign
