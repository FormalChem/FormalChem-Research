import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices3
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays231_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(3,0),(4,3)]⟩]

def terms231_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(11,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(6,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (3,1), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,1), (8,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(2,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(3,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1)]⟩]

theorem identity231_0 : verify c231 (vertices c231 f231) rays231_0 terms231_0 = true := by
  decide +kernel

theorem chart231_0 {q : V → V → ℝ} (hq : Circulation (graph edges231) q)
    (hp : ∀ a b, graph edges231 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays231_0 edges231) :
    Solves c231 (vertices c231 f231) q :=
  solve hq hp _ _ identity231_0 (by decide +kernel) (by decide +kernel) x hx h

def rays231_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(3,0),(4,3)]⟩]

def terms231_1 : List Term :=
  [⟨⟨0,0,1,3⟩, [(11,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(10,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(7,1), (10,1), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(9,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(4,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1)]⟩]

theorem identity231_1 : verify c231 (vertices c231 f231) rays231_1 terms231_1 = true := by
  decide +kernel

theorem chart231_1 {q : V → V → ℝ} (hq : Circulation (graph edges231) q)
    (hp : ∀ a b, graph edges231 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays231_1 edges231) :
    Solves c231 (vertices c231 f231) q :=
  solve hq hp _ _ identity231_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve231 {q : V → V → ℝ} (hq : Circulation (graph edges231) q)
    (hp : ∀ a b, graph edges231 a b → 0 < q a b) :
    Solves c231 (vertices c231 f231) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  rcases le_total (q 0 1) (q 1 0) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 1 0 - q 0 1) (q 1 3) (q 2 4)
    apply chart231_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 3 0 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 0) (q 0 1 - q 1 0) (q 2 1) (q 2 4)
  apply chart231_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays236_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(4,0)]⟩]

def terms236_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(11,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (3,1), (11,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(3,1), (8,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(0,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1)]⟩]

theorem identity236_0 : verify c236 (vertices c236 f236) rays236_0 terms236_0 = true := by
  decide +kernel

theorem chart236_0 {q : V → V → ℝ} (hq : Circulation (graph edges236) q)
    (hp : ∀ a b, graph edges236 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays236_0 edges236) :
    Solves c236 (vertices c236 f236) q :=
  solve hq hp _ _ identity236_0 (by decide +kernel) (by decide +kernel) x hx h

def rays236_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(4,0)]⟩]

def terms236_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(11,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(10,1), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1), (8,1), (10,1), (11,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(7,1), (8,2)]⟩,
   ⟨⟨0,2,0,2⟩, [(10,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1), (9,1), (10,1), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,2), (8,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(9,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(7,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(0,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,2)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1)]⟩]

theorem identity236_1 : verify c236 (vertices c236 f236) rays236_1 terms236_1 = true := by
  decide +kernel

theorem chart236_1 {q : V → V → ℝ} (hq : Circulation (graph edges236) q)
    (hp : ∀ a b, graph edges236 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays236_1 edges236) :
    Solves c236 (vertices c236 f236) q :=
  solve hq hp _ _ identity236_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve236 {q : V → V → ℝ} (hq : Circulation (graph edges236) q)
    (hp : ∀ a b, graph edges236 a b → 0 < q a b) :
    Solves c236 (vertices c236 f236) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 0 1) (q 1 0) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 1 0 - q 0 1) (q 1 3) (q 2 4)
    apply chart236_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 0) (q 0 1 - q 1 0) (q 2 1) (q 2 4)
  apply chart236_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays239_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(2,1),(3,2)]⟩]

def terms239_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(10,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(10,1), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(11,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,1), (6,1), (10,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(6,1), (11,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(5,1)]⟩]

theorem identity239_0 : verify c239 (vertices c239 f239) rays239_0 terms239_0 = true := by
  decide +kernel

theorem chart239_0 {q : V → V → ℝ} (hq : Circulation (graph edges239) q)
    (hp : ∀ a b, graph edges239 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays239_0 edges239) :
    Solves c239 (vertices c239 f239) q :=
  solve hq hp _ _ identity239_0 (by decide +kernel) (by decide +kernel) x hx h

def rays239_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(2,1),(3,2)]⟩]

def terms239_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(10,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(10,1), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(11,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(7,1), (10,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(8,1), (9,1), (10,2), (11,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(9,1), (11,2)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(8,2), (9,1), (10,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(9,2), (11,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(8,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(9,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(5,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,2)]⟩,
   ⟨⟨1,1,2,0⟩, [(5,2)]⟩,
   ⟨⟨1,2,0,1⟩, [(4,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(5,1)]⟩]

theorem identity239_1 : verify c239 (vertices c239 f239) rays239_1 terms239_1 = true := by
  decide +kernel

theorem chart239_1 {q : V → V → ℝ} (hq : Circulation (graph edges239) q)
    (hp : ∀ a b, graph edges239 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays239_1 edges239) :
    Solves c239 (vertices c239 f239) q :=
  solve hq hp _ _ identity239_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve239 {q : V → V → ℝ} (hq : Circulation (graph edges239) q)
    (hp : ∀ a b, graph edges239 a b → 0 < q a b) :
    Solves c239 (vertices c239 f239) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 3 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 2 + 0) = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 3 4) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 0 2 - q 3 4) (q 3 4) (q 3 2)
    apply chart239_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 3 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 0) (q 0 1 - q 1 0) (q 0 2) (q 3 2)
  apply chart239_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays244_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(2,1),(3,4),(4,2)]⟩]

def terms244_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(11,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(10,1), (11,2)]⟩,
   ⟨⟨0,0,3,1⟩, [(10,2), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(10,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(6,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (6,2), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,2), (6,1), (10,1), (11,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(2,1), (10,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(5,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1), (5,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (3,1), (4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1), (1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(4,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1)]⟩]

theorem identity244_0 : verify c244 (vertices c244 f244) rays244_0 terms244_0 = true := by
  decide +kernel

theorem chart244_0 {q : V → V → ℝ} (hq : Circulation (graph edges244) q)
    (hp : ∀ a b, graph edges244 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays244_0 edges244) :
    Solves c244 (vertices c244 f244) q :=
  solve hq hp _ _ identity244_0 (by decide +kernel) (by decide +kernel) x hx h

def rays244_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,3),(2,1),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(2,1),(3,4),(4,2)]⟩]

def terms244_1 : List Term :=
  [⟨⟨0,0,1,3⟩, [(11,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(10,1), (11,2)]⟩,
   ⟨⟨0,0,3,1⟩, [(10,2), (11,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(10,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(9,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(7,1), (8,1), (9,1), (11,2)]⟩,
   ⟨⟨0,1,2,1⟩, [(7,1), (8,2), (10,2), (11,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(8,1), (10,2)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1), (9,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,2), (8,2), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(8,2), (10,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(7,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(8,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(3,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(0,1), (3,1), (4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(0,1), (1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,2), (1,1), (4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,2)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1)]⟩]

theorem identity244_1 : verify c244 (vertices c244 f244) rays244_1 terms244_1 = true := by
  decide +kernel

theorem chart244_1 {q : V → V → ℝ} (hq : Circulation (graph edges244) q)
    (hp : ∀ a b, graph edges244 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays244_1 edges244) :
    Solves c244 (vertices c244 f244) q :=
  solve hq hp _ _ identity244_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve244 {q : V → V → ℝ} (hq : Circulation (graph edges244) q)
    (hp : ∀ a b, graph edges244 a b → 0 < q a b) :
    Solves c244 (vertices c244 f244) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 2 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  rcases le_total (q 4 0) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 0 2 - q 4 0) (q 4 0) (q 4 2)
    apply chart244_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 0) (q 0 1 - q 1 0) (q 0 2) (q 4 2)
  apply chart244_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays251_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,2),(2,4),(4,0)]⟩]

def terms251_0 : List Term :=
  [⟨⟨0,1,1,2⟩, [(9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(6,1), (9,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(6,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(8,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1), (8,1), (9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(5,1), (6,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(7,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(3,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (3,1), (4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(2,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1)]⟩]

theorem identity251_0 : verify c251 (vertices c251 f251) rays251_0 terms251_0 = true := by
  decide +kernel

theorem chart251_0 {q : V → V → ℝ} (hq : Circulation (graph edges251) q)
    (hp : ∀ a b, graph edges251 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays251_0 edges251) :
    Solves c251 (vertices c251 f251) q :=
  solve hq hp _ _ identity251_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve251 {q : V → V → ℝ} (hq : Circulation (graph edges251) q)
    (hp : ∀ a b, graph edges251 a b → 0 < q a b) :
    Solves c251 (vertices c251 f251) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 0) (q 1 3) (q 2 3) (q 2 4)
  apply chart251_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays252_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,0),(2,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms252_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(9,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,1), (9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,1), (7,1), (8,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(3,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1), (3,2), (7,1), (8,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1), (7,2)]⟩,
   ⟨⟨0,3,0,1⟩, [(2,1), (3,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(2,2), (7,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(5,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(0,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (5,1), (6,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(6,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1), (6,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(1,1)]⟩]

theorem identity252_0 : verify c252 (vertices c252 f252) rays252_0 terms252_0 = true := by
  decide +kernel

theorem chart252_0 {q : V → V → ℝ} (hq : Circulation (graph edges252) q)
    (hp : ∀ a b, graph edges252 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays252_0 edges252) :
    Solves c252 (vertices c252 f252) q :=
  solve hq hp _ _ identity252_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve252 {q : V → V → ℝ} (hq : Circulation (graph edges252) q)
    (hp : ∀ a b, graph edges252 a b → 0 < q a b) :
    Solves c252 (vertices c252 f252) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 3) (q 2 4) (q 1 3)
  apply chart252_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays253_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,0),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms253_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(6,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(5,1), (6,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(5,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1), (11,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (5,1), (6,2), (11,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(2,1), (5,2)]⟩,
   ⟨⟨0,2,0,2⟩, [(11,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1), (6,1), (10,1), (11,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,2), (5,1)]⟩,
   ⟨⟨0,3,0,1⟩, [(10,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1), (4,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(4,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(3,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (3,2), (4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (4,2)]⟩,
   ⟨⟨1,2,0,1⟩, [(1,1), (3,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,2), (4,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(1,1)]⟩]

theorem identity253_0 : verify c253 (vertices c253 f253) rays253_0 terms253_0 = true := by
  decide +kernel

theorem chart253_0 {q : V → V → ℝ} (hq : Circulation (graph edges253) q)
    (hp : ∀ a b, graph edges253 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays253_0 edges253) :
    Solves c253 (vertices c253 f253) q :=
  solve hq hp _ _ identity253_0 (by decide +kernel) (by decide +kernel) x hx h

def rays253_1 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(1,3),(3,4),(4,1)]⟩]

def terms253_1 : List Term :=
  [⟨⟨0,0,2,2⟩, [(11,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(10,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(8,1), (9,1), (10,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(8,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(7,1), (9,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(7,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(3,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1), (3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1)]⟩]

theorem identity253_1 : verify c253 (vertices c253 f253) rays253_1 terms253_1 = true := by
  decide +kernel

theorem chart253_1 {q : V → V → ℝ} (hq : Circulation (graph edges253) q)
    (hp : ∀ a b, graph edges253 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays253_1 edges253) :
    Solves c253 (vertices c253 f253) q :=
  solve hq hp _ _ identity253_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve253 {q : V → V → ℝ} (hq : Circulation (graph edges253) q)
    (hp : ∀ a b, graph edges253 a b → 0 < q a b) :
    Solves c253 (vertices c253 f253) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  rcases le_total (q 4 0) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 4 0) (q 0 2 - q 4 0) (q 1 3)
    apply chart253_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
      repeat' apply And.intro
      all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 0) (q 0 1 - q 1 0) (q 0 2) (q 4 1)
  apply chart253_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
