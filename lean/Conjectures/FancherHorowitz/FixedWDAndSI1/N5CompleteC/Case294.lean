import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices7
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices6
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays294_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,3),(3,4),(4,0)]⟩]

def terms294_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(9,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(8,1), (9,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(3,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,2), (7,1), (8,1), (9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,1), (7,2), (8,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(2,1), (3,2)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,2), (3,2), (7,2), (8,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1), (7,2)]⟩,
   ⟨⟨0,3,0,1⟩, [(2,2), (3,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(2,2), (7,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,2), (4,1), (8,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (7,2), (8,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(7,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1), (2,2), (3,2)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,3), (2,4), (7,3), (8,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,2), (4,1), (7,2)]⟩,
   ⟨⟨1,2,0,1⟩, [(1,2), (2,5)]⟩,
   ⟨⟨1,2,1,0⟩, [(2,5), (4,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1), (2,2)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1), (2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1), (2,2), (4,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(2,1), (4,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,2), (1,1), (2,2)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,2), (2,2), (4,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,2), (2,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1)]⟩]

theorem identity294_0 : verify c294 (vertices c294 f294) rays294_0 terms294_0 = true := by
  decide +kernel

theorem chart294_0 {q : V → V → ℝ} (hq : Circulation (graph edges294) q)
    (hp : ∀ a b, graph edges294 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays294_0 edges294) :
    Solves c294 (vertices c294 f294) q :=
  solve hq hp _ _ identity294_0 (by decide +kernel) (by decide +kernel) x hx h

def rays294_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,3),(3,4),(4,0)]⟩]

def terms294_1 : List Term :=
  [⟨⟨0,0,1,3⟩, [(9,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(8,1), (9,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(9,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1), (8,2)]⟩,
   ⟨⟨0,1,2,1⟩, [(5,1), (8,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,2), (4,1), (8,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (7,2), (8,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(7,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1), (4,1), (8,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,2), (7,1), (8,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(4,1), (7,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1), (2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1), (2,2), (4,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(2,1), (4,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩]

theorem identity294_1 : verify c294 (vertices c294 f294) rays294_1 terms294_1 = true := by
  decide +kernel

theorem chart294_1 {q : V → V → ℝ} (hq : Circulation (graph edges294) q)
    (hp : ∀ a b, graph edges294 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays294_1 edges294) :
    Solves c294 (vertices c294 f294) q :=
  solve hq hp _ _ identity294_1 (by decide +kernel) (by decide +kernel) x hx h

def rays294_2 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,3),(3,4),(4,0)]⟩]

def terms294_2 : List Term :=
  [⟨⟨0,1,0,3⟩, [(9,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1), (9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(6,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1), (4,1), (8,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,1), (5,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1), (2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity294_2 : verify c294 (vertices c294 f294) rays294_2 terms294_2 = true := by
  decide +kernel

theorem chart294_2 {q : V → V → ℝ} (hq : Circulation (graph edges294) q)
    (hp : ∀ a b, graph edges294 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays294_2 edges294) :
    Solves c294 (vertices c294 f294) q :=
  solve hq hp _ _ identity294_2 (by decide +kernel) (by decide +kernel) x hx h

theorem solve294 {q : V → V → ℝ} (hq : Circulation (graph edges294) q)
    (hp : ∀ a b, graph edges294 a b → 0 < q a b) :
    Solves c294 (vertices c294 f294) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 3 0) (q 1 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 3 0) (q 1 2 - q 3 0) (q 1 3) (q 0 2)
    apply chart294_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  rcases le_total (q 0 2) (q 3 4) with hcase1 | hcase1
  · let x : X := tuple4 (q 1 2) (q 3 0 - q 1 2) (q 3 4 - q 0 2) (q 0 2)
    apply chart294_1 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2 - q 3 4) (q 3 4)
  apply chart294_2 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays295_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(1,2),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms295_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(4,1), (10,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(4,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(11,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(3,1), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(8,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (8,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(9,1), (10,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1), (9,1), (10,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(8,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(2,2), (5,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩]

theorem identity295_0 : verify c295 (vertices c295 f295) rays295_0 terms295_0 = true := by
  decide +kernel

theorem chart295_0 {q : V → V → ℝ} (hq : Circulation (graph edges295) q)
    (hp : ∀ a b, graph edges295 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays295_0 edges295) :
    Solves c295 (vertices c295 f295) q :=
  solve hq hp _ _ identity295_0 (by decide +kernel) (by decide +kernel) x hx h

def rays295_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms295_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(11,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(9,1), (10,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(8,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (5,1), (6,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(5,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(8,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (5,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity295_1 : verify c295 (vertices c295 f295) rays295_1 terms295_1 = true := by
  decide +kernel

theorem chart295_1 {q : V → V → ℝ} (hq : Circulation (graph edges295) q)
    (hp : ∀ a b, graph edges295 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays295_1 edges295) :
    Solves c295 (vertices c295 f295) q :=
  solve hq hp _ _ identity295_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve295 {q : V → V → ℝ} (hq : Circulation (graph edges295) q)
    (hp : ∀ a b, graph edges295 a b → 0 < q a b) :
    Solves c295 (vertices c295 f295) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  rcases le_total (q 0 1) (q 1 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 0 2) (q 1 2 - q 0 1) (q 1 3)
    apply chart295_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 2) (q 0 1 - q 1 2) (q 0 2) (q 3 4)
  apply chart295_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays296_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms296_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1), (5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(2,1), (4,1), (6,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩]

theorem identity296_0 : verify c296 (vertices c296 f296) rays296_0 terms296_0 = true := by
  decide +kernel

theorem chart296_0 {q : V → V → ℝ} (hq : Circulation (graph edges296) q)
    (hp : ∀ a b, graph edges296 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays296_0 edges296) :
    Solves c296 (vertices c296 f296) q :=
  solve hq hp _ _ identity296_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve296 {q : V → V → ℝ} (hq : Circulation (graph edges296) q)
    (hp : ∀ a b, graph edges296 a b → 0 < q a b) :
    Solves c296 (vertices c296 f296) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (q 3 4)
  apply chart296_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays297_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms297_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(8,1), (9,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(8,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1), (7,1), (9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(5,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(7,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1), (6,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (7,1), (9,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,2), (4,1), (7,1), (8,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(1,1), (4,1), (5,2)]⟩,
   ⟨⟨1,2,1,0⟩, [(2,1), (4,2), (7,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(4,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(1,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,2), (2,2)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,2)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (1,2), (4,1), (5,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,2), (2,2), (4,2), (7,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1), (4,2)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,2), (2,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,2), (4,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity297_0 : verify c297 (vertices c297 f297) rays297_0 terms297_0 = true := by
  decide +kernel

theorem chart297_0 {q : V → V → ℝ} (hq : Circulation (graph edges297) q)
    (hp : ∀ a b, graph edges297 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays297_0 edges297) :
    Solves c297 (vertices c297 f297) q :=
  solve hq hp _ _ identity297_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve297 {q : V → V → ℝ} (hq : Circulation (graph edges297) q)
    (hp : ∀ a b, graph edges297 a b → 0 < q a b) :
    Solves c297 (vertices c297 f297) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (q 4 2)
  apply chart297_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays299_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(4,0)]⟩]

def terms299_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(10,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(9,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(7,1), (10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(6,1), (9,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1), (8,1), (9,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(8,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(3,1), (4,1), (6,1), (7,1), (8,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(5,1), (8,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1), (7,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(5,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(2,1), (3,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(2,1), (8,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(2,1), (4,1), (5,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(4,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(2,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1)]⟩]

theorem identity299_0 : verify c299 (vertices c299 f299) rays299_0 terms299_0 = true := by
  decide +kernel

theorem chart299_0 {q : V → V → ℝ} (hq : Circulation (graph edges299) q)
    (hp : ∀ a b, graph edges299 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays299_0 edges299) :
    Solves c299 (vertices c299 f299) q :=
  solve hq hp _ _ identity299_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve299 {q : V → V → ℝ} (hq : Circulation (graph edges299) q)
    (hp : ∀ a b, graph edges299 a b → 0 < q a b) :
    Solves c299 (vertices c299 f299) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 3 0) (q 3 4) (q 0 2)
  apply chart299_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays301_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(3,0),(4,3)]⟩]

def terms301_0 : List Term :=
  [⟨⟨0,1,0,3⟩, [(11,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(8,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(10,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1), (10,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1), (5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1), (9,1), (10,1), (11,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(2,1), (3,1), (8,1), (9,1), (10,1), (11,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1), (8,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(9,1), (10,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(7,1), (9,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(4,1), (5,2)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (3,1), (5,2)]⟩,
   ⟨⟨2,0,2,0⟩, [(3,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(4,1), (5,1), (9,2), (10,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (2,1), (9,1), (11,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(9,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(4,2), (5,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1), (5,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(4,1), (9,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(4,1)]⟩]

theorem identity301_0 : verify c301 (vertices c301 f301) rays301_0 terms301_0 = true := by
  decide +kernel

theorem chart301_0 {q : V → V → ℝ} (hq : Circulation (graph edges301) q)
    (hp : ∀ a b, graph edges301 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays301_0 edges301) :
    Solves c301 (vertices c301 f301) q :=
  solve hq hp _ _ identity301_0 (by decide +kernel) (by decide +kernel) x hx h

def rays301_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(4,0)]⟩]

def terms301_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(7,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1), (9,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(3,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(0,1), (2,1), (9,1), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(9,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(0,1), (5,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(4,1), (9,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(4,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(2,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(6,1), (7,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(3,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (1,1), (2,2), (8,1), (9,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(6,1), (9,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,2), (3,1), (5,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (1,1), (4,1), (9,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1), (4,2)]⟩,
   ⟨⟨2,0,1,1⟩, [(1,1), (2,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(6,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (3,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,2), (9,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,2), (4,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1)]⟩]

theorem identity301_1 : verify c301 (vertices c301 f301) rays301_1 terms301_1 = true := by
  decide +kernel

theorem chart301_1 {q : V → V → ℝ} (hq : Circulation (graph edges301) q)
    (hp : ∀ a b, graph edges301 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays301_1 edges301) :
    Solves c301 (vertices c301 f301) q :=
  solve hq hp _ _ identity301_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve301 {q : V → V → ℝ} (hq : Circulation (graph edges301) q)
    (hp : ∀ a b, graph edges301 a b → 0 < q a b) :
    Solves c301 (vertices c301 f301) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  rcases le_total (q 4 0) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 1 2) (q 1 3) (q 4 0) (q 0 2 - q 4 0)
    apply chart301_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 2 - q 4 3) (q 4 3) (q 1 3) (q 0 2)
  apply chart301_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays302_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,3),(2,4),(3,0),(4,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,2),(2,4),(4,1)]⟩]

def terms302_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(3,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(4,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,1), (7,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,1), (4,1), (7,1), (12,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(12,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(3,1), (7,2), (8,1), (12,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(8,1), (12,2)]⟩,
   ⟨⟨0,3,0,1⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(8,2), (12,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(8,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1), (5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (5,1), (12,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(11,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1), (7,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (5,1), (6,1), (7,2), (11,1), (12,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(6,1), (11,2), (12,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(5,1), (6,1), (7,1), (8,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(6,2), (8,1), (11,1), (12,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(6,1), (8,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(5,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(6,1), (9,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(10,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(5,1), (6,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(6,1), (10,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(6,1)]⟩]

theorem identity302_0 : verify c302 (vertices c302 f302) rays302_0 terms302_0 = true := by
  decide +kernel

theorem chart302_0 {q : V → V → ℝ} (hq : Circulation (graph edges302) q)
    (hp : ∀ a b, graph edges302 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays302_0 edges302) :
    Solves c302 (vertices c302 f302) q :=
  solve hq hp _ _ identity302_0 (by decide +kernel) (by decide +kernel) x hx h

def rays302_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,2),(2,4),(4,1)]⟩]

def terms302_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(3,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(4,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,1), (5,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (5,1), (12,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(11,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(6,1), (9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(10,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1), (2,1), (4,2)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1), (5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (2,1), (4,1), (5,1), (6,1), (9,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1), (9,1), (10,1), (11,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(5,1), (9,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(9,1), (10,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(0,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,2), (1,1), (2,1), (4,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(1,1), (2,2)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,1), (1,1), (5,1), (9,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(1,1), (2,1), (9,2), (10,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(9,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(1,2), (2,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(1,1), (9,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(1,1)]⟩]

theorem identity302_1 : verify c302 (vertices c302 f302) rays302_1 terms302_1 = true := by
  decide +kernel

theorem chart302_1 {q : V → V → ℝ} (hq : Circulation (graph edges302) q)
    (hp : ∀ a b, graph edges302 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays302_1 edges302) :
    Solves c302 (vertices c302 f302) q :=
  solve hq hp _ _ identity302_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve302 {q : V → V → ℝ} (hq : Circulation (graph edges302) q)
    (hp : ∀ a b, graph edges302 a b → 0 < q a b) :
    Solves c302 (vertices c302 f302) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  rcases le_total (q 4 3) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 0 2 - q 4 3) (q 4 3) (q 1 2)
    apply chart302_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
        q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 1 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 0 1 - q 1 3) (q 1 3) (q 0 2) (q 4 1)
  apply chart302_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays303_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(2,4),(3,2),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,4),(3,2),(4,3)]⟩]

def terms303_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(9,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1), (8,1), (9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(8,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(6,1), (7,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(6,1), (8,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(4,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(2,1), (7,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (2,1), (3,1), (9,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (1,1), (6,1), (7,2)]⟩,
   ⟨⟨1,2,1,0⟩, [(3,2), (6,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(1,1), (6,2)]⟩,
   ⟨⟨2,0,0,2⟩, [(2,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (4,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(0,2), (1,1), (7,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(1,1), (3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(1,2), (6,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(0,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(1,1)]⟩]

theorem identity303_0 : verify c303 (vertices c303 f303) rays303_0 terms303_0 = true := by
  decide +kernel

theorem chart303_0 {q : V → V → ℝ} (hq : Circulation (graph edges303) q)
    (hp : ∀ a b, graph edges303 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays303_0 edges303) :
    Solves c303 (vertices c303 f303) q :=
  solve hq hp _ _ identity303_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve303 {q : V → V → ℝ} (hq : Circulation (graph edges303) q)
    (hp : ∀ a b, graph edges303 a b → 0 < q a b) :
    Solves c303 (vertices c303 f303) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 3 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 2 + 0 = q 4 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (q 4 3)
  apply chart303_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays304_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(1,2),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms304_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(4,1), (11,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(4,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(10,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(9,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(2,1), (9,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(8,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (8,1), (9,1), (10,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(7,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1)]⟩,
   ⟨⟨2,0,0,2⟩, [(6,1)]⟩,
   ⟨⟨2,0,1,1⟩, [(0,1), (6,1), (9,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,0,1⟩, [(5,1), (7,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,0,1⟩, [(5,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩]

theorem identity304_0 : verify c304 (vertices c304 f304) rays304_0 terms304_0 = true := by
  decide +kernel

theorem chart304_0 {q : V → V → ℝ} (hq : Circulation (graph edges304) q)
    (hp : ∀ a b, graph edges304 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays304_0 edges304) :
    Solves c304 (vertices c304 f304) q :=
  solve hq hp _ _ identity304_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve304 {q : V → V → ℝ} (hq : Circulation (graph edges304) q)
    (hp : ∀ a b, graph edges304 a b → 0 < q a b) :
    Solves c304 (vertices c304 f304) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 1 2 + (q 0 2 + 0)) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 4 1) (q 4 2)
  apply chart304_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
