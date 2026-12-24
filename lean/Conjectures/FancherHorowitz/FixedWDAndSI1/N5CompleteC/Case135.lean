import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Vertices1
import Conjectures.FancherHorowitz.FixedWDAndSI1.N5CompleteC.Rates

namespace FancherHorowitz.FixedWDAndSI1.N5

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

noncomputable section

def rays135_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,0),(2,4),(3,1),(4,3)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,0),(3,1)]⟩]

def terms135_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,0,4,0⟩, [(7,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(4,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (3,1), (8,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(2,1), (7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(3,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(6,1)]⟩,
   ⟨⟨1,0,3,0⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1)]⟩]

theorem identity135_0 : verify c135 (vertices c135 f135) rays135_0 terms135_0 = true := by
  decide +kernel

theorem chart135_0 {q : V → V → ℝ} (hq : Circulation (graph edges135) q)
    (hp : ∀ a b, graph edges135 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays135_0 edges135) :
    Solves c135 (vertices c135 f135) q :=
  solve hq hp _ _ identity135_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve135 {q : V → V → ℝ} (hq : Circulation (graph edges135) q)
    (hp : ∀ a b, graph edges135 a b → 0 < q a b) :
    Solves c135 (vertices c135 f135) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 3 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 1 + 0 = q 4 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 1) (q 2 4) (q 0 3)
  apply chart135_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays141_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,0),(2,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,0),(3,4),(4,1)]⟩]

def terms141_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(8,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(7,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(4,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (3,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(3,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(6,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(5,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1)]⟩]

theorem identity141_0 : verify c141 (vertices c141 f141) rays141_0 terms141_0 = true := by
  decide +kernel

theorem chart141_0 {q : V → V → ℝ} (hq : Circulation (graph edges141) q)
    (hp : ∀ a b, graph edges141 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays141_0 edges141) :
    Solves c141 (vertices c141 f141) q :=
  solve hq hp _ _ identity141_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve141 {q : V → V → ℝ} (hq : Circulation (graph edges141) q)
    (hp : ∀ a b, graph edges141 a b → 0 < q a b) :
    Solves c141 (vertices c141 f141) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 1) (q 2 4) (q 0 3)
  apply chart141_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays144_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,0),(2,1),(3,2)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,0),(3,4),(4,1)]⟩]

def terms144_0 : List Term :=
  [⟨⟨0,0,1,3⟩, [(8,1)]⟩,
   ⟨⟨0,0,2,2⟩, [(3,1), (8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(3,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(7,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(2,1), (7,1), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(2,1), (3,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(5,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(4,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1)]⟩]

theorem identity144_0 : verify c144 (vertices c144 f144) rays144_0 terms144_0 = true := by
  decide +kernel

theorem chart144_0 {q : V → V → ℝ} (hq : Circulation (graph edges144) q)
    (hp : ∀ a b, graph edges144 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays144_0 edges144) :
    Solves c144 (vertices c144 f144) q :=
  solve hq hp _ _ identity144_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve144 {q : V → V → ℝ} (hq : Circulation (graph edges144) q)
    (hp : ∀ a b, graph edges144 a b → 0 < q a b) :
    Solves c144 (vertices c144 f144) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 3 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 2 + 0) = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 2 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 3 2) (q 3 4)
  apply chart144_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays150_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,0),(3,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,0),(2,1),(3,4),(4,2)]⟩]

def terms150_0 : List Term :=
  [⟨⟨0,0,0,4⟩, [(8,1)]⟩,
   ⟨⟨0,0,1,3⟩, [(4,1), (8,2)]⟩,
   ⟨⟨0,0,2,2⟩, [(4,2), (8,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(4,1)]⟩,
   ⟨⟨0,1,0,3⟩, [(7,1), (8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(3,1), (4,1), (7,2), (8,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(3,2), (4,1), (7,1)]⟩,
   ⟨⟨0,1,3,0⟩, [(3,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(7,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(2,1), (7,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,0,0,3⟩, [(6,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(1,1), (6,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(1,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(5,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(0,1), (5,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(0,1)]⟩]

theorem identity150_0 : verify c150 (vertices c150 f150) rays150_0 terms150_0 = true := by
  decide +kernel

theorem chart150_0 {q : V → V → ℝ} (hq : Circulation (graph edges150) q)
    (hp : ∀ a b, graph edges150 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays150_0 edges150) :
    Solves c150 (vertices c150 f150) q :=
  solve hq hp _ _ identity150_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve150 {q : V → V → ℝ} (hq : Circulation (graph edges150) q)
    (hp : ∀ a b, graph edges150 a b → 0 < q a b) :
    Solves c150 (vertices c150 f150) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 1 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 0 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 4 1) (q 4 2)
  apply chart150_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays155_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(2,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(3,4),(4,0)]⟩]

def terms155_0 : List Term :=
  [⟨⟨1,0,1,2⟩, [(4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(2,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (2,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1)]⟩]

theorem identity155_0 : verify c155 (vertices c155 f155) rays155_0 terms155_0 = true := by
  decide +kernel

theorem chart155_0 {q : V → V → ℝ} (hq : Circulation (graph edges155) q)
    (hp : ∀ a b, graph edges155 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays155_0 edges155) :
    Solves c155 (vertices c155 f155) q :=
  solve hq hp _ _ identity155_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve155 {q : V → V → ℝ} (hq : Circulation (graph edges155) q)
    (hp : ∀ a b, graph edges155 a b → 0 < q a b) :
    Solves c155 (vertices c155 f155) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 3) (q 2 4) (q 0 3)
  apply chart155_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays156_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,2),(1,0),(2,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(0,3),(1,0),(3,4),(4,1)]⟩]

def terms156_0 : List Term :=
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
   ⟨⟨1,0,1,2⟩, [(6,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(5,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(1,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (4,1), (5,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(4,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (4,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1)]⟩]

theorem identity156_0 : verify c156 (vertices c156 f156) rays156_0 terms156_0 = true := by
  decide +kernel

theorem chart156_0 {q : V → V → ℝ} (hq : Circulation (graph edges156) q)
    (hp : ∀ a b, graph edges156 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays156_0 edges156) :
    Solves c156 (vertices c156 f156) q :=
  solve hq hp _ _ identity156_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve156 {q : V → V → ℝ} (hq : Circulation (graph edges156) q)
    (hp : ∀ a b, graph edges156 a b → 0 < q a b) :
    Solves c156 (vertices c156 f156) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 3) (q 2 4) (q 0 3)
  apply chart156_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays158_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(2,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(3,4),(4,0)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms158_0 : List Term :=
  [⟨⟨1,0,1,2⟩, [(4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(2,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1)]⟩]

theorem identity158_0 : verify c158 (vertices c158 f158) rays158_0 terms158_0 = true := by
  decide +kernel

theorem chart158_0 {q : V → V → ℝ} (hq : Circulation (graph edges158) q)
    (hp : ∀ a b, graph edges158 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays158_0 edges158) :
    Solves c158 (vertices c158 f158) q :=
  solve hq hp _ _ identity158_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve158 {q : V → V → ℝ} (hq : Circulation (graph edges158) q)
    (hp : ∀ a b, graph edges158 a b → 0 < q a b) :
    Solves c158 (vertices c158 f158) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 2)
  apply chart158_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

def rays160_0 : List Ray :=
  [⟨⟨1,0,0,0⟩, [(0,1),(1,0)]⟩,
   ⟨⟨0,1,0,0⟩, [(0,2),(1,0),(2,3),(3,4),(4,1)]⟩,
   ⟨⟨0,0,1,0⟩, [(0,3),(1,0),(3,4),(4,1)]⟩,
   ⟨⟨0,0,0,1⟩, [(2,3),(3,4),(4,2)]⟩]

def terms160_0 : List Term :=
  [⟨⟨0,0,2,2⟩, [(9,1)]⟩,
   ⟨⟨0,0,3,1⟩, [(8,1)]⟩,
   ⟨⟨0,1,1,2⟩, [(6,1), (9,1)]⟩,
   ⟨⟨0,1,2,1⟩, [(6,1), (7,1), (8,2)]⟩,
   ⟨⟨0,1,3,0⟩, [(7,1)]⟩,
   ⟨⟨0,2,0,2⟩, [(6,1)]⟩,
   ⟨⟨0,2,1,1⟩, [(5,1), (6,2), (7,1), (8,1)]⟩,
   ⟨⟨0,2,2,0⟩, [(5,1), (7,2)]⟩,
   ⟨⟨0,3,0,1⟩, [(5,1), (6,1)]⟩,
   ⟨⟨0,3,1,0⟩, [(5,2), (7,1)]⟩,
   ⟨⟨0,4,0,0⟩, [(5,1)]⟩,
   ⟨⟨1,0,1,2⟩, [(4,1)]⟩,
   ⟨⟨1,0,2,1⟩, [(3,1)]⟩,
   ⟨⟨1,1,0,2⟩, [(2,1)]⟩,
   ⟨⟨1,1,1,1⟩, [(1,1), (2,1), (3,1)]⟩,
   ⟨⟨1,1,2,0⟩, [(1,1)]⟩,
   ⟨⟨1,2,0,1⟩, [(0,1), (2,1)]⟩,
   ⟨⟨1,2,1,0⟩, [(0,1), (1,1)]⟩,
   ⟨⟨1,3,0,0⟩, [(0,1)]⟩]

theorem identity160_0 : verify c160 (vertices c160 f160) rays160_0 terms160_0 = true := by
  decide +kernel

theorem chart160_0 {q : V → V → ℝ} (hq : Circulation (graph edges160) q)
    (hp : ∀ a b, graph edges160 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays160_0 edges160) :
    Solves c160 (vertices c160 f160) q :=
  solve hq hp _ _ identity160_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve160 {q : V → V → ℝ} (hq : Circulation (graph edges160) q)
    (hp : ∀ a b, graph edges160 a b → 0 < q a b) :
    Solves c160 (vertices c160 f160) q := by
  have h0 : q 0 3 + (q 0 2 + (q 0 1 + 0)) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 0 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 0 3 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 0 3) (q 4 2)
  apply chart160_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp only [x, Mon.eval, tuple4, pow_zero, pow_one, one_mul, mul_one, add_zero, and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | linarith only [h0,h1,h2,h3]

end

end FancherHorowitz.FixedWDAndSI1.N5
