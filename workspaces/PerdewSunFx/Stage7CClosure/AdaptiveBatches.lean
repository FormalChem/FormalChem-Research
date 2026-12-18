import Stage7CClosure.AdaptiveCover
import Stage7CClosure.AdaptiveBatch010
import Stage7CClosure.AdaptiveBatch011
import Stage7CClosure.AdaptiveBatch048
import Stage7CClosure.AdaptiveBatch051
import Stage7CClosure.AdaptiveBatch052
import Stage7CClosure.AdaptiveBatch054
import Stage7CClosure.AdaptiveBatch055
import Stage7CClosure.AdaptiveBatch056
import Stage7CClosure.AdaptiveBatch057
import Stage7CClosure.AdaptiveBatch060

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def completed : List Signed.RowPlan := [
  Signed.signed010,
  Signed.signed011,
  Signed.signed048,
  Signed.signed051,
  Signed.signed052,
  Signed.signed054,
  Signed.signed055,
  Signed.signed056,
  Signed.signed057,
  Signed.signed060]

private theorem done010 : Full.Complete Signed.signed010 :=
  complete batch010 (by decide +kernel)

private theorem done011 : Full.Complete Signed.signed011 :=
  complete batch011 (by decide +kernel)

private theorem done048 : Full.Complete Signed.signed048 :=
  complete batch048 (by decide +kernel)

private theorem done051 : Full.Complete Signed.signed051 :=
  complete batch051 (by decide +kernel)

private theorem done052 : Full.Complete Signed.signed052 :=
  complete batch052 (by decide +kernel)

private theorem done054 : Full.Complete Signed.signed054 :=
  complete batch054 (by decide +kernel)

private theorem done055 : Full.Complete Signed.signed055 :=
  complete batch055 (by decide +kernel)

private theorem done056 : Full.Complete Signed.signed056 :=
  complete batch056 (by decide +kernel)

private theorem done057 : Full.Complete Signed.signed057 :=
  complete batch057 (by decide +kernel)

private theorem done060 : Full.Complete Signed.signed060 :=
  complete batch060 (by decide +kernel)

theorem all_complete : ∀ x ∈ completed, Full.Complete x :=
  Full.prepend done010 (
  Full.prepend done011 (
  Full.prepend done048 (
  Full.prepend done051 (
  Full.prepend done052 (
  Full.prepend done054 (
  Full.prepend done055 (
  Full.prepend done056 (
  Full.prepend done057 (
  Full.prepend done060 (
  by simp))))))))))

end Stage7C.Adaptive
