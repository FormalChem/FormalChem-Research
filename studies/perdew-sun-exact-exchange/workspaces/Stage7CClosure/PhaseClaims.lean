import Stage7CClosure.PhaseLeaves0580
import Stage7CClosure.PhaseLeaves0750
import Stage7CClosure.PhaseLeaves1250
import Stage7CClosure.PhaseLeaves1251
import Stage7CClosure.PhaseLeaves1252
import Stage7CClosure.PhaseLeaves1253

noncomputable section
namespace Stage7C.Phase.Vector
open PerdewSunSchurPSD6

/-- Exact boxes certified by the frozen rows, in strip and cell order. -/
def completed : List S6Box := [
  Band058.target Band058.cell09,
  Band075.target Band075.cell09,
  Envelope.first125,
  Band125.target Band125.cell01,
  Band125.target Band125.cell02,
  Band125.target Band125.cell03,
  Band125.target Band125.cell04,
  Band125.target Band125.cell05,
  Band125.target Band125.cell06,
  Band125.target Band125.cell07,
  Band125.target Band125.cell08,
  Band125.target Band125.cell09,
  Band125.target Band125.cell10,
  Band125.target Band125.cell11,
  Band125.target Band125.cell12,
  Band125.target Band125.cell13,
  Band125.target Band125.cell14]

private theorem cons {z : S6Box} {zs : List S6Box} (h : LeafBound z)
    (hs : ∀ w ∈ zs, LeafBound w) : ∀ w ∈ z :: zs, LeafBound w := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl|hw
  · exact h
  · exact hs w hw

theorem certified : ∀ z ∈ completed, LeafBound z :=
  cons Band058.leaf09 (
  cons Band075.leaf09 (
  cons Band125.first (
  cons Band125.leaf01 (
  cons Band125.leaf02 (
  cons Band125.leaf03 (
  cons Band125.leaf04 (
  cons Band125.leaf05 (
  cons Band125.leaf06 (
  cons Band125.leaf07 (
  cons Band125.leaf08 (
  cons Band125.leaf09 (
  cons Band125.leaf10 (
  cons Band125.leaf11 (
  cons Band125.leaf12 (
  cons Band125.leaf13 (
  cons Band125.leaf14 (
  by simp)))))))))))))))))

end Stage7C.Phase.Vector
