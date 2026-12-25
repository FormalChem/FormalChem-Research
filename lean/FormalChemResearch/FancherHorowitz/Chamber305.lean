module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles7
public import FormalChemResearch.FancherHorowitz.Certificates.Weights7

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays305_0 := readRays Certificates.Five.rays305_0
def terms305_0 := readTerms Certificates.Five.terms305_0

theorem identity305_0 : verify c305 (vertices c305 f305) rays305_0 terms305_0 = true := by
  decide +kernel

theorem chart305_0 {q : V → V → ℝ} (hq : Balanced (graph edges305) q)
    (hp : ∀ a b, graph edges305 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays305_0 edges305) :
    Solves c305 (vertices c305 f305) q :=
  solve hq hp _ _ identity305_0 (by decide +kernel) (by decide +kernel) x hx h

def rays305_1 := readRays Certificates.Five.rays305_1
def terms305_1 := readTerms Certificates.Five.terms305_1

theorem identity305_1 : verify c305 (vertices c305 f305) rays305_1 terms305_1 = true := by
  decide +kernel

theorem chart305_1 {q : V → V → ℝ} (hq : Balanced (graph edges305) q)
    (hp : ∀ a b, graph edges305 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays305_1 edges305) :
    Solves c305 (vertices c305 f305) q :=
  solve hq hp _ _ identity305_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve305 {q : V → V → ℝ} (hq : Balanced (graph edges305) q)
    (hp : ∀ a b, graph edges305 a b → 0 < q a b) :
    Solves c305 (vertices c305 f305) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 3 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 2 3 * q 1 4) (q 2 4 * q 1 3) with h | h
  · let s := q 1 4 / q 1 3
    have hs : 0 ≤ s := (div_pos p3 p2).le
    have hx : q 1 3 * s = q 1 4 := mul_div_cancel₀ _ p2.ne'
    have ht : 0 ≤ q 2 4 - s * q 2 3 := by
      apply sub_nonneg.mpr
      apply le_of_mul_le_mul_left _ p2
      rw [← mul_assoc, hx]
      linarith only [h]
    let x : X := tuple4 (q 1 3) s (q 2 3) (q 2 4 - s * q 2 3)
    apply chart305_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨1,1,0,0⟩ x + (Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 2 4 = Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 4 = Mon.eval ⟨1,1,0,0⟩ x + 0 ∧
        q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,1,0,0⟩ x + 0) ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3,hx]
  let s := q 1 3 / q 1 4
  have hs : 0 ≤ s := (div_pos p2 p3).le
  have hx : q 1 4 * s = q 1 3 := mul_div_cancel₀ _ p3.ne'
  have ht : 0 ≤ q 2 3 - s * q 2 4 := by
    apply sub_nonneg.mpr
    apply le_of_mul_le_mul_left _ p3
    rw [← mul_assoc, hx]
    linarith only [h]
  let x : X := tuple4 (q 1 4) s (q 2 4) (q 2 3 - s * q 2 4)
  apply chart305_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨1,1,0,0⟩ x + (Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 4 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨1,1,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,1,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,1,0,0⟩ x + 0) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3,hx]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
