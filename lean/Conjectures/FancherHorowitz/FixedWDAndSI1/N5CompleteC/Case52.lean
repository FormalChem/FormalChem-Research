import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices0
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays52_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩]

def terms52_0 : List Term :=
  [⟨⟨0,1,3,0⟩, [(4,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1), (4,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,2), (2,1), (3,1), (4,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1), (2,2), (3,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(2,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (1,2)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,2), (1,2), (2,2), (3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1), (2,2)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,2), (1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,2), (2,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity52_0 : verify c52 (vertices c52 f52) rays52_0 terms52_0 = true := by
  decide +kernel

theorem chart52_0 {q : V → V → ℝ} (hq : Circulation (graph edges52) q)
    (hp : ∀ a b, graph edges52 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays52_0 edges52) :
    Solves c52 (vertices c52 f52) q :=
  solve hq hp _ _ identity52_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve52 {q : V → V → ℝ} (hq : Circulation (graph edges52) q)
    (hp : ∀ a b, graph edges52 a b → 0 < q a b) :
    Solves c52 (vertices c52 f52) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (0)
  apply chart52_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays55_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(3,0),(4,3)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(3,0),(4,3)]⟩]

def terms55_0 : List Term :=
  [⟨⟨0,1,3,0⟩, [(4,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (2,1), (3,1), (4,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(2,1), (3,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (1,2)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1), (2,2), (3,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(2,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,2), (1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(0,1)]⟩]

theorem identity55_0 : verify c55 (vertices c55 f55) rays55_0 terms55_0 = true := by
  decide +kernel

theorem chart55_0 {q : V → V → ℝ} (hq : Circulation (graph edges55) q)
    (hp : ∀ a b, graph edges55 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays55_0 edges55) :
    Solves c55 (vertices c55 f55) q :=
  solve hq hp _ _ identity55_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve55 {q : V → V → ℝ} (hq : Circulation (graph edges55) q)
    (hp : ∀ a b, graph edges55 a b → 0 < q a b) :
    Solves c55 (vertices c55 f55) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (0)
  apply chart55_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays57_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩]

def terms57_0 : List Term :=
  [⟨⟨0,2,2,0⟩, [(4,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(2,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(0,1)]⟩]

theorem identity57_0 : verify c57 (vertices c57 f57) rays57_0 terms57_0 = true := by
  decide +kernel

theorem chart57_0 {q : V → V → ℝ} (hq : Circulation (graph edges57) q)
    (hp : ∀ a b, graph edges57 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays57_0 edges57) :
    Solves c57 (vertices c57 f57) q :=
  solve hq hp _ _ identity57_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve57 {q : V → V → ℝ} (hq : Circulation (graph edges57) q)
    (hp : ∀ a b, graph edges57 a b → 0 < q a b) :
    Solves c57 (vertices c57 f57) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 1 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2) (0)
  apply chart57_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays61_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(1,2),(2,3),(3,4),(4,1)]⟩]

def terms61_0 : List Term :=
  [⟨⟨0,1,3,0⟩, [(4,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(2,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(1,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1)]⟩]

theorem identity61_0 : verify c61 (vertices c61 f61) rays61_0 terms61_0 = true := by
  decide +kernel

theorem chart61_0 {q : V → V → ℝ} (hq : Circulation (graph edges61) q)
    (hp : ∀ a b, graph edges61 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays61_0 edges61) :
    Solves c61 (vertices c61 f61) q :=
  solve hq hp _ _ identity61_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve61 {q : V → V → ℝ} (hq : Circulation (graph edges61) q)
    (hp : ∀ a b, graph edges61 a b → 0 < q a b) :
    Solves c61 (vertices c61 f61) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 3 4) (0)
  apply chart61_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays63_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(1,2),(2,3),(3,1)]⟩]

def terms63_0 : List Term :=
  [⟨⟨0,2,2,0⟩, [(3,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(4,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1), (3,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (2,1), (4,2)]⟩,
   ⟨⟨1,3,0,0⟩, [(2,1)]⟩,
   ⟨⟨2,0,2,0⟩, [(0,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(0,2), (1,1), (2,1), (4,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(1,1), (2,2)]⟩,
   ⟨⟨3,0,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨3,1,0,0⟩, [(1,2), (2,1)]⟩,
   ⟨⟨4,0,0,0⟩, [(1,1)]⟩]

theorem identity63_0 : verify c63 (vertices c63 f63) rays63_0 terms63_0 = true := by
  decide +kernel

theorem chart63_0 {q : V → V → ℝ} (hq : Circulation (graph edges63) q)
    (hp : ∀ a b, graph edges63 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays63_0 edges63) :
    Solves c63 (vertices c63 f63) q :=
  solve hq hp _ _ identity63_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve63 {q : V → V → ℝ} (hq : Circulation (graph edges63) q)
    (hp : ∀ a b, graph edges63 a b → 0 < q a b) :
    Solves c63 (vertices c63 f63) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 2 + 0 = q 3 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 3 1) (0)
  apply chart63_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 3 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays65_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,3),(3,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,1),(1,4),(2,3),(3,0),(4,2)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,3),(3,0)]⟩]

def terms65_0 : List Term :=
  [⟨⟨0,2,2,0⟩, [(4,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(3,1), (4,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (1,1), (4,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1), (3,1)]⟩,
   ⟨⟨2,1,1,0⟩, [(1,1)]⟩,
   ⟨⟨2,2,0,0⟩, [(0,1)]⟩]

theorem identity65_0 : verify c65 (vertices c65 f65) rays65_0 terms65_0 = true := by
  decide +kernel

theorem chart65_0 {q : V → V → ℝ} (hq : Circulation (graph edges65) q)
    (hp : ∀ a b, graph edges65 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays65_0 edges65) :
    Solves c65 (vertices c65 f65) q :=
  solve hq hp _ _ identity65_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve65 {q : V → V → ℝ} (hq : Circulation (graph edges65) q)
    (hp : ∀ a b, graph edges65 a b → 0 < q a b) :
    Solves c65 (vertices c65 f65) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 4 + (q 1 3 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 4 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 3) (q 1 4) (q 0 2) (0)
  apply chart65_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
