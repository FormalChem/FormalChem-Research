import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis039
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns059002
import Stage7CClosure.SignColumns059003
import Stage7CClosure.SignWindows059000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job059_0024 : Job table059 :=
  ⟨Adaptive.basis0236, some columns059_009, values059% Adaptive.basis0236, 0, (0,0,1), 78347002531157641731812498, 1927, [(slice059_000_0, true)]⟩
theorem ok059_0024 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0024 = true := by decide +kernel

def job059_0025 : Job table059 :=
  ⟨radial0001, some columns059_010, values059% radial0001, 0, (0,0,1), 72796966444169445353832117, 1929, [(slice059_000_0, false)]⟩
theorem ok059_0025 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0025 = true := by decide +kernel

def job059_0026 : Job table059 :=
  ⟨Adaptive.basis0143, some columns059_010, values059% Adaptive.basis0143, 0, (0,0,1), 72695144145121513961592410, 1931, [(slice059_000_0, false)]⟩
theorem ok059_0026 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0026 = true := by decide +kernel

def job059_0027 : Job table059 :=
  ⟨Adaptive.basis0144, some columns059_011, values059% Adaptive.basis0144, 0, (0,0,1), 77213105149893442840546079, 1933, [(slice059_000_0, false)]⟩
theorem ok059_0027 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0027 = true := by decide +kernel

def job059_0028 : Job table059 :=
  ⟨Adaptive.basis0047, some columns059_012, values059% Adaptive.basis0047, 0, (0,0,1), 80921314485666778621125574, 1934, [(slice059_000_0, false)]⟩
theorem ok059_0028 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0028 = true := by decide +kernel

def job059_0029 : Job table059 :=
  ⟨Adaptive.basis0048, some columns059_013, values059% Adaptive.basis0048, 0, (0,0,1), 88956353967564295376750872, 1936, [(slice059_000_0, false)]⟩
theorem ok059_0029 : run table059 39498725052511399921235775176310784 45989096125679934456898895587835904 0 job059_0029 = true := by decide +kernel


end Stage7C.Sign
