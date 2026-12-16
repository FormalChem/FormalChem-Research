import Stage7CClosure.GeneralCover
import Stage7CClosure.GeneralBatch023
import Stage7CClosure.GeneralBatch024
import Stage7CClosure.GeneralBatch033
import Stage7CClosure.GeneralBatch037
import Stage7CClosure.GeneralBatch040
import Stage7CClosure.GeneralBatch041
import Stage7CClosure.GeneralBatch043
import Stage7CClosure.GeneralBatch044
import Stage7CClosure.GeneralBatch045
import Stage7CClosure.GeneralBatch046
import Stage7CClosure.GeneralBatch047
import Stage7CClosure.GeneralBatch049
import Stage7CClosure.GeneralBatch050
import Stage7CClosure.GeneralBatch053

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def completed : List Signed.RowPlan := [
  Signed.signed023,
  Signed.signed024,
  Signed.signed033,
  Signed.signed037,
  Signed.signed040,
  Signed.signed041,
  Signed.signed043,
  Signed.signed044,
  Signed.signed045,
  Signed.signed046,
  Signed.signed047,
  Signed.signed049,
  Signed.signed050,
  Signed.signed053]

private theorem done023 : Full.Complete Signed.signed023 :=
  complete batch023 (by decide +kernel)

private theorem done024 : Full.Complete Signed.signed024 :=
  complete batch024 (by decide +kernel)

private theorem done033 : Full.Complete Signed.signed033 :=
  complete batch033 (by decide +kernel)

private theorem done037 : Full.Complete Signed.signed037 :=
  complete batch037 (by decide +kernel)

private theorem done040 : Full.Complete Signed.signed040 :=
  complete batch040 (by decide +kernel)

private theorem done041 : Full.Complete Signed.signed041 :=
  complete batch041 (by decide +kernel)

private theorem done043 : Full.Complete Signed.signed043 :=
  complete batch043 (by decide +kernel)

private theorem done044 : Full.Complete Signed.signed044 :=
  complete batch044 (by decide +kernel)

private theorem done045 : Full.Complete Signed.signed045 :=
  complete batch045 (by decide +kernel)

private theorem done046 : Full.Complete Signed.signed046 :=
  complete batch046 (by decide +kernel)

private theorem done047 : Full.Complete Signed.signed047 :=
  complete batch047 (by decide +kernel)

private theorem done049 : Full.Complete Signed.signed049 :=
  complete batch049 (by decide +kernel)

private theorem done050 : Full.Complete Signed.signed050 :=
  complete batch050 (by decide +kernel)

private theorem done053 : Full.Complete Signed.signed053 :=
  complete batch053 (by decide +kernel)

theorem all_complete : ∀ x ∈ completed, Full.Complete x :=
  Full.prepend done023 (
  Full.prepend done024 (
  Full.prepend done033 (
  Full.prepend done037 (
  Full.prepend done040 (
  Full.prepend done041 (
  Full.prepend done043 (
  Full.prepend done044 (
  Full.prepend done045 (
  Full.prepend done046 (
  Full.prepend done047 (
  Full.prepend done049 (
  Full.prepend done050 (
  Full.prepend done053 (
  by simp))))))))))))))

end Stage7C.General
