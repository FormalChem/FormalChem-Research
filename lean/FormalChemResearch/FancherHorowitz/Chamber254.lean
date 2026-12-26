module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles4
public import FormalChemResearch.FancherHorowitz.Certificates.Weights4

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays254_0 := readRays Certificates.Five.rays254_0
def terms254_0 := readTerms Certificates.Five.terms254_0

theorem identity254_0 : verify c254 (vertices c254 f254) rays254_0 terms254_0 = true := by
  decide +kernel

theorem chart254_0 {q : V → V → ℝ} (hq : Balanced (graph edges254) q)
    (hp : ∀ a b, graph edges254 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays254_0 edges254) :
    Solves c254 (vertices c254 f254) q :=
  solve hq hp _ _ identity254_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve254 {q : V → V → ℝ} (hq : Balanced (graph edges254) q)
    (hp : ∀ a b, graph edges254 a b → 0 < q a b) :
    Solves c254 (vertices c254 f254) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 1 0) (q 1 3) (q 0 2) (q 4 2)
  apply chart254_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays256_0 := readRays Certificates.Five.rays256_0
def terms256_0 := readTerms Certificates.Five.terms256_0

theorem identity256_0 : verify c256 (vertices c256 f256) rays256_0 terms256_0 = true := by
  decide +kernel

theorem chart256_0 {q : V → V → ℝ} (hq : Balanced (graph edges256) q)
    (hp : ∀ a b, graph edges256 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays256_0 edges256) :
    Solves c256 (vertices c256 f256) q :=
  solve hq hp _ _ identity256_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve256 {q : V → V → ℝ} (hq : Balanced (graph edges256) q)
    (hp : ∀ a b, graph edges256 a b → 0 < q a b) :
    Solves c256 (vertices c256 f256) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 0 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 0 2) (q 1 3) (q 4 2)
  apply chart256_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays262_0 := readRays Certificates.Five.rays262_0
def terms262_0 := readTerms Certificates.Five.terms262_0

theorem identity262_0 : verify c262 (vertices c262 f262) rays262_0 terms262_0 = true := by
  decide +kernel

theorem chart262_0 {q : V → V → ℝ} (hq : Balanced (graph edges262) q)
    (hp : ∀ a b, graph edges262 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays262_0 edges262) :
    Solves c262 (vertices c262 f262) q :=
  solve hq hp _ _ identity262_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve262 {q : V → V → ℝ} (hq : Balanced (graph edges262) q)
    (hp : ∀ a b, graph edges262 a b → 0 < q a b) :
    Solves c262 (vertices c262 f262) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 1) (q 3 0) (q 3 4)
  apply chart262_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays265_0 := readRays Certificates.Five.rays265_0
def terms265_0 := readTerms Certificates.Five.terms265_0

theorem identity265_0 : verify c265 (vertices c265 f265) rays265_0 terms265_0 = true := by
  decide +kernel

theorem chart265_0 {q : V → V → ℝ} (hq : Balanced (graph edges265) q)
    (hp : ∀ a b, graph edges265 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays265_0 edges265) :
    Solves c265 (vertices c265 f265) q :=
  solve hq hp _ _ identity265_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve265 {q : V → V → ℝ} (hq : Balanced (graph edges265) q)
    (hp : ∀ a b, graph edges265 a b → 0 < q a b) :
    Solves c265 (vertices c265 f265) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 3 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 1) (q 3 1) (q 3 4)
  apply chart265_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays269_0 := readRays Certificates.Five.rays269_0
def terms269_0 := readTerms Certificates.Five.terms269_0

theorem identity269_0 : verify c269 (vertices c269 f269) rays269_0 terms269_0 = true := by
  decide +kernel

theorem chart269_0 {q : V → V → ℝ} (hq : Balanced (graph edges269) q)
    (hp : ∀ a b, graph edges269 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays269_0 edges269) :
    Solves c269 (vertices c269 f269) q :=
  solve hq hp _ _ identity269_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve269 {q : V → V → ℝ} (hq : Balanced (graph edges269) q)
    (hp : ∀ a b, graph edges269 a b → 0 < q a b) :
    Solves c269 (vertices c269 f269) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 2 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + (q 2 1 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 1 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 1) (q 4 0) (q 4 1)
  apply chart269_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays276_0 := readRays Certificates.Five.rays276_0
def terms276_0 := readTerms Certificates.Five.terms276_0

theorem identity276_0 : verify c276 (vertices c276 f276) rays276_0 terms276_0 = true := by
  decide +kernel

theorem chart276_0 {q : V → V → ℝ} (hq : Balanced (graph edges276) q)
    (hp : ∀ a b, graph edges276 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays276_0 edges276) :
    Solves c276 (vertices c276 f276) q :=
  solve hq hp _ _ identity276_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve276 {q : V → V → ℝ} (hq : Balanced (graph edges276) q)
    (hp : ∀ a b, graph edges276 a b → 0 < q a b) :
    Solves c276 (vertices c276 f276) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 3 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 1 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 0) (q 3 1) (q 2 4)
  apply chart276_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays279_0 := readRays Certificates.Five.rays279_0
def terms279_0 := readTerms Certificates.Five.terms279_0

theorem identity279_0 : verify c279 (vertices c279 f279) rays279_0 terms279_0 = true := by
  decide +kernel

theorem chart279_0 {q : V → V → ℝ} (hq : Balanced (graph edges279) q)
    (hp : ∀ a b, graph edges279 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays279_0 edges279) :
    Solves c279 (vertices c279 f279) q :=
  solve hq hp _ _ identity279_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve279 {q : V → V → ℝ} (hq : Balanced (graph edges279) q)
    (hp : ∀ a b, graph edges279 a b → 0 < q a b) :
    Solves c279 (vertices c279 f279) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + (q 1 0 + 0)) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 0) (q 3 4) (q 2 4)
  apply chart279_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays280_0 := readRays Certificates.Five.rays280_0
def terms280_0 := readTerms Certificates.Five.terms280_0

theorem identity280_0 : verify c280 (vertices c280 f280) rays280_0 terms280_0 = true := by
  decide +kernel

theorem chart280_0 {q : V → V → ℝ} (hq : Balanced (graph edges280) q)
    (hp : ∀ a b, graph edges280 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays280_0 edges280) :
    Solves c280 (vertices c280 f280) q :=
  solve hq hp _ _ identity280_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve280 {q : V → V → ℝ} (hq : Balanced (graph edges280) q)
    (hp : ∀ a b, graph edges280 a b → 0 < q a b) :
    Solves c280 (vertices c280 f280) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 0) (q 3 4) (q 2 4)
  apply chart280_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
