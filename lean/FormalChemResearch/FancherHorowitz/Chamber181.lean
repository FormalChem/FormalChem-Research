module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles3
public import FormalChemResearch.FancherHorowitz.Certificates.Weights3

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays181_0 := readRays Certificates.Five.rays181_0
def terms181_0 := readTerms Certificates.Five.terms181_0

theorem identity181_0 : verify c181 (vertices c181 f181) rays181_0 terms181_0 = true := by
  decide +kernel

theorem chart181_0 {q : V → V → ℝ} (hq : Balanced (graph edges181) q)
    (hp : ∀ a b, graph edges181 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays181_0 edges181) :
    Solves c181 (vertices c181 f181) q :=
  solve hq hp _ _ identity181_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve181 {q : V → V → ℝ} (hq : Balanced (graph edges181) q)
    (hp : ∀ a b, graph edges181 a b → 0 < q a b) :
    Solves c181 (vertices c181 f181) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 1)
  apply chart181_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
