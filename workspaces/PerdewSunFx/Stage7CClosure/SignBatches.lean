import Stage7CClosure.SignBatch058
import Stage7CClosure.SignBatch059
import Stage7CClosure.SignBatch061
import Stage7CClosure.SignBatch062
import Stage7CClosure.SignBatch063
import Stage7CClosure.SignBatch064
import Stage7CClosure.SignBatch065
import Stage7CClosure.SignBatch066
import Stage7CClosure.SignBatch067
import Stage7CClosure.SignBatch068
import Stage7CClosure.SignBatch069
import Stage7CClosure.SignBatch070
import Stage7CClosure.SignCover

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def completed : List Signed.RowPlan := [
  Signed.signed058,
  Signed.signed059,
  Signed.signed061,
  Signed.signed062,
  Signed.signed063,
  Signed.signed064,
  Signed.signed065,
  Signed.signed066,
  Signed.signed067,
  Signed.signed068,
  Signed.signed069,
  Signed.signed070]

private theorem prepend {p : Signed.RowPlan} {xs : List Signed.RowPlan}
    (h : Complete p) (hs : ∀ y ∈ xs, Complete y) : ∀ y ∈ p::xs, Complete y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h
  · exact hs _ hy

theorem done058 : Complete Signed.signed058 :=
  complete batch058 (by decide +kernel)

theorem done059 : Complete Signed.signed059 :=
  complete batch059 (by decide +kernel)

theorem done061 : Complete Signed.signed061 :=
  complete batch061 (by decide +kernel)

theorem done062 : Complete Signed.signed062 :=
  complete batch062 (by decide +kernel)

theorem done063 : Complete Signed.signed063 :=
  complete batch063 (by decide +kernel)

theorem done064 : Complete Signed.signed064 :=
  complete batch064 (by decide +kernel)

theorem done065 : Complete Signed.signed065 :=
  complete batch065 (by decide +kernel)

theorem done066 : Complete Signed.signed066 :=
  complete batch066 (by decide +kernel)

theorem done067 : Complete Signed.signed067 :=
  complete batch067 (by decide +kernel)

theorem done068 : Complete Signed.signed068 :=
  complete batch068 (by decide +kernel)

theorem done069 : Complete Signed.signed069 :=
  complete batch069 (by decide +kernel)

theorem done070 : Complete Signed.signed070 :=
  complete batch070 (by decide +kernel)

theorem all_complete : ∀ x ∈ completed, Complete x :=
  prepend done058 (
  prepend done059 (
  prepend done061 (
  prepend done062 (
  prepend done063 (
  prepend done064 (
  prepend done065 (
  prepend done066 (
  prepend done067 (
  prepend done068 (
  prepend done069 (
  prepend done070 (
  by simp))))))))))))

end Stage7C.Sign
