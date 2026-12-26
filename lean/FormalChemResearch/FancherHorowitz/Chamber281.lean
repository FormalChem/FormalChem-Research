module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles5
public import FormalChemResearch.FancherHorowitz.Certificates.Weights5

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays281_0 := readRays Certificates.Five.rays281_0
def terms281_0 := readTerms Certificates.Five.terms281_0

theorem identity281_0 : verify c281 (vertices c281 f281) rays281_0 terms281_0 = true := by
  decide +kernel

theorem chart281_0 {q : V → V → ℝ} (hq : Balanced (graph edges281) q)
    (hp : ∀ a b, graph edges281 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays281_0 edges281) :
    Solves c281 (vertices c281 f281) q :=
  solve hq hp _ _ identity281_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve281 {q : V → V → ℝ} (hq : Balanced (graph edges281) q)
    (hp : ∀ a b, graph edges281 a b → 0 < q a b) :
    Solves c281 (vertices c281 f281) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 2 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 2 3) (q 4 1) (q 4 3)
  apply chart281_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays282_0 := readRays Certificates.Five.rays282_0
def terms282_0 := readTerms Certificates.Five.terms282_0

theorem identity282_0 : verify c282 (vertices c282 f282) rays282_0 terms282_0 = true := by
  decide +kernel

theorem chart282_0 {q : V → V → ℝ} (hq : Balanced (graph edges282) q)
    (hp : ∀ a b, graph edges282 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays282_0 edges282) :
    Solves c282 (vertices c282 f282) q :=
  solve hq hp _ _ identity282_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve282 {q : V → V → ℝ} (hq : Balanced (graph edges282) q)
    (hp : ∀ a b, graph edges282 a b → 0 < q a b) :
    Solves c282 (vertices c282 f282) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 3 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 1) (q 3 4) (q 2 4)
  apply chart282_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays285_0 := readRays Certificates.Five.rays285_0
def terms285_0 := readTerms Certificates.Five.terms285_0

theorem identity285_0 : verify c285 (vertices c285 f285) rays285_0 terms285_0 = true := by
  decide +kernel

theorem chart285_0 {q : V → V → ℝ} (hq : Balanced (graph edges285) q)
    (hp : ∀ a b, graph edges285 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays285_0 edges285) :
    Solves c285 (vertices c285 f285) q :=
  solve hq hp _ _ identity285_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve285 {q : V → V → ℝ} (hq : Balanced (graph edges285) q)
    (hp : ∀ a b, graph edges285 a b → 0 < q a b) :
    Solves c285 (vertices c285 f285) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + (q 1 0 + 0)) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 0) (q 4 0) (q 4 2)
  apply chart285_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays286_0 := readRays Certificates.Five.rays286_0
def terms286_0 := readTerms Certificates.Five.terms286_0

theorem identity286_0 : verify c286 (vertices c286 f286) rays286_0 terms286_0 = true := by
  decide +kernel

theorem chart286_0 {q : V → V → ℝ} (hq : Balanced (graph edges286) q)
    (hp : ∀ a b, graph edges286 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays286_0 edges286) :
    Solves c286 (vertices c286 f286) q :=
  solve hq hp _ _ identity286_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve286 {q : V → V → ℝ} (hq : Balanced (graph edges286) q)
    (hp : ∀ a b, graph edges286 a b → 0 < q a b) :
    Solves c286 (vertices c286 f286) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 0 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 0) (q 4 1) (q 4 2)
  apply chart286_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays287_0 := readRays Certificates.Five.rays287_0
def terms287_0 := readTerms Certificates.Five.terms287_0

theorem identity287_0 : verify c287 (vertices c287 f287) rays287_0 terms287_0 = true := by
  decide +kernel

theorem chart287_0 {q : V → V → ℝ} (hq : Balanced (graph edges287) q)
    (hp : ∀ a b, graph edges287 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays287_0 edges287) :
    Solves c287 (vertices c287 f287) q :=
  solve hq hp _ _ identity287_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve287 {q : V → V → ℝ} (hq : Balanced (graph edges287) q)
    (hp : ∀ a b, graph edges287 a b → 0 < q a b) :
    Solves c287 (vertices c287 f287) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 3 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 0 2 + 0 := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 1) (q 4 0) (q 4 1)
  apply chart287_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays288_0 := readRays Certificates.Five.rays288_0
def terms288_0 := readTerms Certificates.Five.terms288_0

theorem identity288_0 : verify c288 (vertices c288 f288) rays288_0 terms288_0 = true := by
  decide +kernel

theorem chart288_0 {q : V → V → ℝ} (hq : Balanced (graph edges288) q)
    (hp : ∀ a b, graph edges288 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays288_0 edges288) :
    Solves c288 (vertices c288 f288) q :=
  solve hq hp _ _ identity288_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve288 {q : V → V → ℝ} (hq : Balanced (graph edges288) q)
    (hp : ∀ a b, graph edges288 a b → 0 < q a b) :
    Solves c288 (vertices c288 f288) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 1 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 3 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 1) (q 4 0) (q 4 2)
  apply chart288_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 0 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays289_0 := readRays Certificates.Five.rays289_0
def terms289_0 := readTerms Certificates.Five.terms289_0

theorem identity289_0 : verify c289 (vertices c289 f289) rays289_0 terms289_0 = true := by
  decide +kernel

theorem chart289_0 {q : V → V → ℝ} (hq : Balanced (graph edges289) q)
    (hp : ∀ a b, graph edges289 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays289_0 edges289) :
    Solves c289 (vertices c289 f289) q :=
  solve hq hp _ _ identity289_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve289 {q : V → V → ℝ} (hq : Balanced (graph edges289) q)
    (hp : ∀ a b, graph edges289 a b → 0 < q a b) :
    Solves c289 (vertices c289 f289) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 1 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 0 + 0 = q 4 1 + (q 3 1 + (q 0 1 + 0)) := balance hq (by decide +kernel) 1
  have h2 : q 2 3 + 0 = q 4 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + (q 3 1 + 0) = q 2 3 + 0 := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 0 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 3 1 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 2 := hp _ _ (by decide +kernel)
  let x : X := tuple4 (q 0 1) (q 3 1) (q 4 1) (q 4 2)
  apply chart289_0 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 3 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 1 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 1 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays290_0 := readRays Certificates.Five.rays290_0
def terms290_0 := readTerms Certificates.Five.terms290_0

theorem identity290_0 : verify c290 (vertices c290 f290) rays290_0 terms290_0 = true := by
  decide +kernel

theorem chart290_0 {q : V → V → ℝ} (hq : Balanced (graph edges290) q)
    (hp : ∀ a b, graph edges290 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays290_0 edges290) :
    Solves c290 (vertices c290 f290) q :=
  solve hq hp _ _ identity290_0 (by decide +kernel) (by decide +kernel) x hx h

def rays290_1 := readRays Certificates.Five.rays290_1
def terms290_1 := readTerms Certificates.Five.terms290_1

theorem identity290_1 : verify c290 (vertices c290 f290) rays290_1 terms290_1 = true := by
  decide +kernel

theorem chart290_1 {q : V → V → ℝ} (hq : Balanced (graph edges290) q)
    (hp : ∀ a b, graph edges290 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays290_1 edges290) :
    Solves c290 (vertices c290 f290) q :=
  solve hq hp _ _ identity290_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve290 {q : V → V → ℝ} (hq : Balanced (graph edges290) q)
    (hp : ∀ a b, graph edges290 a b → 0 < q a b) :
    Solves c290 (vertices c290 f290) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + (q 3 0 + 0) := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 2 4) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 1 2) (q 1 3) (q 0 2 - q 2 4) (q 2 4)
    apply chart290_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
        q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 2 3) (q 1 2 - q 2 3) (q 1 3) (q 0 2)
  apply chart290_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
      q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
