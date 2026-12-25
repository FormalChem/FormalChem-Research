module

public import FormalChemResearch.FancherHorowitz.OrthantBounds
public import FormalChemResearch.FancherHorowitz.Profiles6

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

def extra293_0 := readPt (Certificates.Five.extra293[0]?.getD [])
theorem bound293_0 : certify (vertices c293 f293) extra293_0
    (Certificates.Five.cells293_0.map convertCell) = true := by decide +kernel

def extra293_1 := readPt (Certificates.Five.extra293[1]?.getD [])
theorem bound293_1 : certify (vertices c293 f293) extra293_1
    (Certificates.Five.cells293_1.map convertCell) = true := by decide +kernel
def B293 := vertices c293 f293 ++ [extra293_0,extra293_1]

theorem losses293 {u : V → ℝ} {d : K → ℝ} {b : ℝ} (hu : ∑ a, u a = 0)
    (h : Loss u d b (vertices c293 f293)) : Loss u d b B293 := by
  intro p hp
  simp only [B293, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h' | rfl | rfl
  · exact h _ h'
  · exact certified bound293_0 hu h
  · exact certified bound293_1 hu h

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
