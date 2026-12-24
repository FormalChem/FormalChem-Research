import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Extra300

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays300_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,3),(2,4),(3,0),(4,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(1,2),(2,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms300_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(9,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(11,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1), (10,1), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(8,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(4,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(6,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(12,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1), (7,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(2,1), (3,1), (11,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (3,1), (7,1), (8,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(3,1), (8,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(2,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(3,1)]⟩]

theorem identity300_0 : verify c300 B300 rays300_0 terms300_0 = true := by
  decide +kernel

theorem chart300_0 {q : V → V → ℝ} (hq : Circulation (graph edges300) q)
    (hp : ∀ a b, graph edges300 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays300_0 edges300) :
    Solves c300 B300 q :=
  solve hq hp _ _ identity300_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve300 {q : V → V → ℝ} (hq : Circulation (graph edges300) q)
    (hp : ∀ a b, graph edges300 a b → 0 < q a b) :
    Solves c300 B300 q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 1 2) (q 3 4)
  apply chart300_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
