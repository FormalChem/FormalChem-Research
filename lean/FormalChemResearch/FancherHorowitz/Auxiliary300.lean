module

public import FormalChemResearch.FancherHorowitz.OrthantBounds
public import FormalChemResearch.FancherHorowitz.Profiles7

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

def extra300_0 := readPt (Certificates.Five.extra300[0]?.getD [])
theorem bound300_0 : certify (vertices c300 f300) extra300_0
    (Certificates.Five.cells300_0.map convertCell) = true := by decide +kernel
def B300 := vertices c300 f300 ++ [extra300_0]

theorem losses300 {u : V → ℝ} {d : K → ℝ} {b : ℝ} (hu : ∑ a, u a = 0)
    (h : Loss u d b (vertices c300 f300)) : Loss u d b B300 := by
  intro p hp
  simp only [B300, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h' | rfl
  · exact h _ h'
  · exact certified bound300_0 hu h

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
