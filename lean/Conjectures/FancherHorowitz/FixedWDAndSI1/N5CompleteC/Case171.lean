import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices2
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays171_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,4),(2,3),(3,1),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,4),(3,1),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,2),(2,3),(3,1)]⟩]

def terms171_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(7,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(4,1), (7,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(4,1), (6,1), (8,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(6,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(4,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(4,2), (5,1), (6,1), (8,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(5,1), (6,2)]⟩,
   ⟨⟨0,3,0,1⟩, [(4,1), (5,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(5,2), (6,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (7,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (8,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1), (4,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (1,1), (2,1), (4,1), (6,1), (8,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(3,1), (6,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (2,1), (4,1), (5,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(2,1), (3,1), (5,1), (6,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(2,1), (5,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(0,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(2,1)]⟩]

theorem identity171_0 : verify c171 (vertices c171 f171) rays171_0 terms171_0 = true := by
  decide +kernel

theorem chart171_0 {q : V → V → ℝ} (hq : Circulation (graph edges171) q)
    (hp : ∀ a b, graph edges171 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays171_0 edges171) :
    Solves c171 (vertices c171 f171) q :=
  solve hq hp _ _ identity171_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve171 {q : V → V → ℝ} (hq : Circulation (graph edges171) q)
    (hp : ∀ a b, graph edges171 a b → 0 < q a b) :
    Solves c171 (vertices c171 f171) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 2 + 0) = q 3 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 1 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 1 2)
  apply chart171_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays172_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(3,4),(4,0)]⟩]

def terms172_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(8,1), (10,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(8,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(6,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(2,1), (4,1), (5,1), (10,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1), (4,1), (7,1), (8,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(5,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(4,1), (7,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,1), (2,1), (3,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,2)]⟩,
   ⟨⟨2,1,0,1⟩, [(1,1), (4,1), (5,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (2,1), (4,2), (7,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,2), (2,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1), (4,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity172_0 : verify c172 (vertices c172 f172) rays172_0 terms172_0 = true := by
  decide +kernel

theorem chart172_0 {q : V → V → ℝ} (hq : Circulation (graph edges172) q)
    (hp : ∀ a b, graph edges172 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays172_0 edges172) :
    Solves c172 (vertices c172 f172) q :=
  solve hq hp _ _ identity172_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve172 {q : V → V → ℝ} (hq : Circulation (graph edges172) q)
    (hp : ∀ a b, graph edges172 a b → 0 < q a b) :
    Solves c172 (vertices c172 f172) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 4) (q 0 2) (q 0 3)
  apply chart172_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays173_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,2),(2,4),(3,1),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,4),(3,1),(4,0)]⟩]

def terms173_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(9,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(3,1), (9,2)]⟩,
   ⟨⟨0,0,3,1⟩, [(3,2), (9,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(3,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (8,2), (9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,2), (3,1), (8,1), (9,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(2,1), (3,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1), (7,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(4,1), (9,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1), (4,2), (9,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(3,1), (4,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1), (8,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,1), (5,1), (8,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (4,1), (8,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(6,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(6,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(4,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(4,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(5,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(5,1)]⟩]

theorem identity173_0 : verify c173 (vertices c173 f173) rays173_0 terms173_0 = true := by
  decide +kernel

theorem chart173_0 {q : V → V → ℝ} (hq : Circulation (graph edges173) q)
    (hp : ∀ a b, graph edges173 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays173_0 edges173) :
    Solves c173 (vertices c173 f173) q :=
  solve hq hp _ _ identity173_0 (by decide +kernel) (by decide +kernel) x hx h

def rays173_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,2),(2,4),(3,1),(4,0)]⟩]

def terms173_1 : List Term :=
  [⟨⟨0,0,0,4⟩, [(3,1)]⟩,
   ⟨⟨0,0,1,3⟩, [(2,1), (3,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(2,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(3,1), (4,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(1,1), (4,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(6,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(4,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(0,1), (3,2)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1), (3,1), (4,2)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,1), (5,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(0,2), (3,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity173_1 : verify c173 (vertices c173 f173) rays173_1 terms173_1 = true := by
  decide +kernel

theorem chart173_1 {q : V → V → ℝ} (hq : Circulation (graph edges173) q)
    (hp : ∀ a b, graph edges173 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays173_1 edges173) :
    Solves c173 (vertices c173 f173) q :=
  solve hq hp _ _ identity173_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve173 {q : V → V → ℝ} (hq : Circulation (graph edges173) q)
    (hp : ∀ a b, graph edges173 a b → 0 < q a b) :
    Solves c173 (vertices c173 f173) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 2 + 0) = q 3 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 1 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 1 2) (q 0 3) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 0 2) (q 1 2) (q 0 3 - q 1 2)
    apply chart173_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
        q 3 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 1 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 0 1 - q 1 4) (q 1 4) (q 0 2) (q 0 3)
  apply chart173_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 3 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays174_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(2,4),(3,2),(4,0)]⟩]

def terms174_0 : List Term :=
  [⟨⟨0,1,0,3⟩, [(7,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(5,1), (7,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(5,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(4,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (2,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(2,1), (3,1), (6,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (3,1), (4,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(3,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (3,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity174_0 : verify c174 (vertices c174 f174) rays174_0 terms174_0 = true := by
  decide +kernel

theorem chart174_0 {q : V → V → ℝ} (hq : Circulation (graph edges174) q)
    (hp : ∀ a b, graph edges174 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays174_0 edges174) :
    Solves c174 (vertices c174 f174) q :=
  solve hq hp _ _ identity174_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve174 {q : V → V → ℝ} (hq : Circulation (graph edges174) q)
    (hp : ∀ a b, graph edges174 a b → 0 < q a b) :
    Solves c174 (vertices c174 f174) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 3 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 2 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 4) (q 0 2) (q 0 3)
  apply chart174_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 3 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays175_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(3,4),(4,0)]⟩]

def terms175_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(2,1), (4,1), (6,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity175_0 : verify c175 (vertices c175 f175) rays175_0 terms175_0 = true := by
  decide +kernel

theorem chart175_0 {q : V → V → ℝ} (hq : Circulation (graph edges175) q)
    (hp : ∀ a b, graph edges175 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays175_0 edges175) :
    Solves c175 (vertices c175 f175) q :=
  solve hq hp _ _ identity175_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve175 {q : V → V → ℝ} (hq : Circulation (graph edges175) q)
    (hp : ∀ a b, graph edges175 a b → 0 < q a b) :
    Solves c175 (vertices c175 f175) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 4) (q 0 2) (q 0 3)
  apply chart175_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays176_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,2),(2,3),(3,4),(4,1)]⟩]

def terms176_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(9,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(8,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(6,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1), (7,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1), (6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1), (7,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(5,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(4,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (4,1), (8,1), (9,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (8,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(2,1), (4,2), (5,1), (6,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (7,1), (8,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(2,2), (4,1), (5,2)]⟩,
   ⟨⟨1,2,1,0⟩, [(2,1), (3,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(2,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(0,1), (4,2)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,2), (4,1), (8,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,2), (2,2), (4,2), (5,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1), (2,1), (3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1), (2,2)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,2), (4,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,2), (2,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity176_0 : verify c176 (vertices c176 f176) rays176_0 terms176_0 = true := by
  decide +kernel

theorem chart176_0 {q : V → V → ℝ} (hq : Circulation (graph edges176) q)
    (hp : ∀ a b, graph edges176 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays176_0 edges176) :
    Solves c176 (vertices c176 f176) q :=
  solve hq hp _ _ identity176_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve176 {q : V → V → ℝ} (hq : Circulation (graph edges176) q)
    (hp : ∀ a b, graph edges176 a b → 0 < q a b) :
    Solves c176 (vertices c176 f176) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 1)
  apply chart176_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays177_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms177_0 : List Term :=
  [⟨⟨1,0,1,2⟩, [(7,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(6,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(4,1), (5,1), (6,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(4,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(3,1), (5,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(3,1), (4,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(3,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1), (2,1), (6,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(2,2), (3,2)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1), (3,1), (4,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1), (3,2)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,2), (3,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity177_0 : verify c177 (vertices c177 f177) rays177_0 terms177_0 = true := by
  decide +kernel

theorem chart177_0 {q : V → V → ℝ} (hq : Circulation (graph edges177) q)
    (hp : ∀ a b, graph edges177 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays177_0 edges177) :
    Solves c177 (vertices c177 f177) q :=
  solve hq hp _ _ identity177_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve177 {q : V → V → ℝ} (hq : Circulation (graph edges177) q)
    (hp : ∀ a b, graph edges177 a b → 0 < q a b) :
    Solves c177 (vertices c177 f177) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 2)
  apply chart177_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays179_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(2,4),(3,2),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,2),(2,4),(4,1)]⟩]

def terms179_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(7,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(6,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(5,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(4,1), (6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(4,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (3,1), (6,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (3,1), (4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (2,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (3,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩]

theorem identity179_0 : verify c179 (vertices c179 f179) rays179_0 terms179_0 = true := by
  decide +kernel

theorem chart179_0 {q : V → V → ℝ} (hq : Circulation (graph edges179) q)
    (hp : ∀ a b, graph edges179 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays179_0 edges179) :
    Solves c179 (vertices c179 f179) q :=
  solve hq hp _ _ identity179_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve179 {q : V → V → ℝ} (hq : Circulation (graph edges179) q)
    (hp : ∀ a b, graph edges179 a b → 0 < q a b) :
    Solves c179 (vertices c179 f179) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 3 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 2 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 1)
  apply chart179_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
