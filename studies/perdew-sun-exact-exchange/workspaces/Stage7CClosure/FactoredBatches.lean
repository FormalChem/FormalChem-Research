import Stage7CClosure.FactoredCover
import Stage7CClosure.SignedBatch020
import Stage7CClosure.FactoredBatch020
import Stage7CClosure.SignedBatch022
import Stage7CClosure.FactoredBatch022
import Stage7CClosure.SignedBatch027
import Stage7CClosure.FactoredBatch027
import Stage7CClosure.SignedBatch028
import Stage7CClosure.FactoredBatch028
import Stage7CClosure.SignedBatch031
import Stage7CClosure.FactoredBatch031
import Stage7CClosure.SignedBatch034
import Stage7CClosure.FactoredBatch034

namespace Stage7C.Factored
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def completed : List Completed := [
  (Signed.signed020, batch020),
  (Signed.signed022, batch022),
  (Signed.signed027, batch027),
  (Signed.signed028, batch028),
  (Signed.signed031, batch031),
  (Signed.signed034, batch034)]

private theorem done020 : Done (Signed.signed020, batch020) :=
  ⟨rfl, by decide +kernel, batch020_ok⟩

private theorem done022 : Done (Signed.signed022, batch022) :=
  ⟨rfl, by decide +kernel, batch022_ok⟩

private theorem done027 : Done (Signed.signed027, batch027) :=
  ⟨rfl, by decide +kernel, batch027_ok⟩

private theorem done028 : Done (Signed.signed028, batch028) :=
  ⟨rfl, by decide +kernel, batch028_ok⟩

private theorem done031 : Done (Signed.signed031, batch031) :=
  ⟨rfl, by decide +kernel, batch031_ok⟩

private theorem done034 : Done (Signed.signed034, batch034) :=
  ⟨rfl, by decide +kernel, batch034_ok⟩

theorem all_done : ∀ x ∈ completed, Done x :=
  done_cons done020 (
  done_cons done022 (
  done_cons done027 (
  done_cons done028 (
  done_cons done031 (
  done_cons done034 (
  by simp))))))

end Stage7C.Factored
