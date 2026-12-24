import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices0
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays113_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,0),(2,1),(3,2)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,4),(2,1),(3,2),(4,3)]⟩]

def terms113_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(8,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(7,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(6,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(4,1), (5,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(5,1), (7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(4,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(0,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(2,1)]⟩]

theorem identity113_0 : verify c113 (vertices c113 f113) rays113_0 terms113_0 = true := by
  decide +kernel

theorem chart113_0 {q : V → V → ℝ} (hq : Circulation (graph edges113) q)
    (hp : ∀ a b, graph edges113 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays113_0 edges113) :
    Solves c113 (vertices c113 f113) q :=
  solve hq hp _ _ identity113_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve113 {q : V → V → ℝ} (hq : Circulation (graph edges113) q)
    (hp : ∀ a b, graph edges113 a b → 0 < q a b) :
    Solves c113 (vertices c113 f113) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 3 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 2 + 0 = q 4 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 1 4)
  apply chart113_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays116_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,0),(2,1),(3,4),(4,2)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,4),(2,1),(4,2)]⟩]

def terms116_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(7,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(4,1), (5,1), (8,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(5,1), (7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(4,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(3,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1)]⟩]

theorem identity116_0 : verify c116 (vertices c116 f116) rays116_0 terms116_0 = true := by
  decide +kernel

theorem chart116_0 {q : V → V → ℝ} (hq : Circulation (graph edges116) q)
    (hp : ∀ a b, graph edges116 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays116_0 edges116) :
    Solves c116 (vertices c116 f116) q :=
  solve hq hp _ _ identity116_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve116 {q : V → V → ℝ} (hq : Circulation (graph edges116) q)
    (hp : ∀ a b, graph edges116 a b → 0 < q a b) :
    Solves c116 (vertices c116 f116) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 1 4)
  apply chart116_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
