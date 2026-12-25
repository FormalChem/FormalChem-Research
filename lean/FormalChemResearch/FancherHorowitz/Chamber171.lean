module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles2
public import FormalChemResearch.FancherHorowitz.Certificates.Weights2

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays171_0 := readRays Certificates.Five.rays171_0
def terms171_0 := readTerms Certificates.Five.terms171_0

theorem identity171_0 : verify c171 (vertices c171 f171) rays171_0 terms171_0 = true := by
  decide +kernel

theorem chart171_0 {q : V → V → ℝ} (hq : Balanced (graph edges171) q)
    (hp : ∀ a b, graph edges171 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays171_0 edges171) :
    Solves c171 (vertices c171 f171) q :=
  solve hq hp _ _ identity171_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve171 {q : V → V → ℝ} (hq : Balanced (graph edges171) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays172_0 := readRays Certificates.Five.rays172_0
def terms172_0 := readTerms Certificates.Five.terms172_0

theorem identity172_0 : verify c172 (vertices c172 f172) rays172_0 terms172_0 = true := by
  decide +kernel

theorem chart172_0 {q : V → V → ℝ} (hq : Balanced (graph edges172) q)
    (hp : ∀ a b, graph edges172 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays172_0 edges172) :
    Solves c172 (vertices c172 f172) q :=
  solve hq hp _ _ identity172_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve172 {q : V → V → ℝ} (hq : Balanced (graph edges172) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays173_0 := readRays Certificates.Five.rays173_0
def terms173_0 := readTerms Certificates.Five.terms173_0

theorem identity173_0 : verify c173 (vertices c173 f173) rays173_0 terms173_0 = true := by
  decide +kernel

theorem chart173_0 {q : V → V → ℝ} (hq : Balanced (graph edges173) q)
    (hp : ∀ a b, graph edges173 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays173_0 edges173) :
    Solves c173 (vertices c173 f173) q :=
  solve hq hp _ _ identity173_0 (by decide +kernel) (by decide +kernel) x hx h

def rays173_1 := readRays Certificates.Five.rays173_1
def terms173_1 := readTerms Certificates.Five.terms173_1

theorem identity173_1 : verify c173 (vertices c173 f173) rays173_1 terms173_1 = true := by
  decide +kernel

theorem chart173_1 {q : V → V → ℝ} (hq : Balanced (graph edges173) q)
    (hp : ∀ a b, graph edges173 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays173_1 edges173) :
    Solves c173 (vertices c173 f173) q :=
  solve hq hp _ _ identity173_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve173 {q : V → V → ℝ} (hq : Balanced (graph edges173) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays174_0 := readRays Certificates.Five.rays174_0
def terms174_0 := readTerms Certificates.Five.terms174_0

theorem identity174_0 : verify c174 (vertices c174 f174) rays174_0 terms174_0 = true := by
  decide +kernel

theorem chart174_0 {q : V → V → ℝ} (hq : Balanced (graph edges174) q)
    (hp : ∀ a b, graph edges174 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays174_0 edges174) :
    Solves c174 (vertices c174 f174) q :=
  solve hq hp _ _ identity174_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve174 {q : V → V → ℝ} (hq : Balanced (graph edges174) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays175_0 := readRays Certificates.Five.rays175_0
def terms175_0 := readTerms Certificates.Five.terms175_0

theorem identity175_0 : verify c175 (vertices c175 f175) rays175_0 terms175_0 = true := by
  decide +kernel

theorem chart175_0 {q : V → V → ℝ} (hq : Balanced (graph edges175) q)
    (hp : ∀ a b, graph edges175 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays175_0 edges175) :
    Solves c175 (vertices c175 f175) q :=
  solve hq hp _ _ identity175_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve175 {q : V → V → ℝ} (hq : Balanced (graph edges175) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays176_0 := readRays Certificates.Five.rays176_0
def terms176_0 := readTerms Certificates.Five.terms176_0

theorem identity176_0 : verify c176 (vertices c176 f176) rays176_0 terms176_0 = true := by
  decide +kernel

theorem chart176_0 {q : V → V → ℝ} (hq : Balanced (graph edges176) q)
    (hp : ∀ a b, graph edges176 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays176_0 edges176) :
    Solves c176 (vertices c176 f176) q :=
  solve hq hp _ _ identity176_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve176 {q : V → V → ℝ} (hq : Balanced (graph edges176) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays177_0 := readRays Certificates.Five.rays177_0
def terms177_0 := readTerms Certificates.Five.terms177_0

theorem identity177_0 : verify c177 (vertices c177 f177) rays177_0 terms177_0 = true := by
  decide +kernel

theorem chart177_0 {q : V → V → ℝ} (hq : Balanced (graph edges177) q)
    (hp : ∀ a b, graph edges177 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays177_0 edges177) :
    Solves c177 (vertices c177 f177) q :=
  solve hq hp _ _ identity177_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve177 {q : V → V → ℝ} (hq : Balanced (graph edges177) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays179_0 := readRays Certificates.Five.rays179_0
def terms179_0 := readTerms Certificates.Five.terms179_0

theorem identity179_0 : verify c179 (vertices c179 f179) rays179_0 terms179_0 = true := by
  decide +kernel

theorem chart179_0 {q : V → V → ℝ} (hq : Balanced (graph edges179) q)
    (hp : ∀ a b, graph edges179 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays179_0 edges179) :
    Solves c179 (vertices c179 f179) q :=
  solve hq hp _ _ identity179_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve179 {q : V → V → ℝ} (hq : Balanced (graph edges179) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
