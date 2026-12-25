module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles6
public import FormalChemResearch.FancherHorowitz.Certificates.Weights6
public import FormalChemResearch.FancherHorowitz.Auxiliary293

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays293_0 := readRays Certificates.Five.rays293_0
def terms293_0 := readTerms Certificates.Five.terms293_0

theorem identity293_0 : verify c293 B293 rays293_0 terms293_0 = true := by
  decide +kernel

theorem chart293_0 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_0 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_0 (by decide +kernel) (by decide +kernel) x hx h

def rays293_1 := readRays Certificates.Five.rays293_1
def terms293_1 := readTerms Certificates.Five.terms293_1

theorem identity293_1 : verify c293 B293 rays293_1 terms293_1 = true := by
  decide +kernel

theorem chart293_1 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_1 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_1 (by decide +kernel) (by decide +kernel) x hx h

def rays293_2 := readRays Certificates.Five.rays293_2
def terms293_2 := readTerms Certificates.Five.terms293_2

theorem identity293_2 : verify c293 B293 rays293_2 terms293_2 = true := by
  decide +kernel

theorem chart293_2 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_2 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_2 (by decide +kernel) (by decide +kernel) x hx h

def rays293_3 := readRays Certificates.Five.rays293_3
def terms293_3 := readTerms Certificates.Five.terms293_3

theorem identity293_3 : verify c293 B293 rays293_3 terms293_3 = true := by
  decide +kernel

theorem chart293_3 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_3 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_3 (by decide +kernel) (by decide +kernel) x hx h

def rays293_4 := readRays Certificates.Five.rays293_4
def terms293_4 := readTerms Certificates.Five.terms293_4

theorem identity293_4 : verify c293 B293 rays293_4 terms293_4 = true := by
  decide +kernel

theorem chart293_4 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_4 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_4 (by decide +kernel) (by decide +kernel) x hx h

def rays293_5 := readRays Certificates.Five.rays293_5
def terms293_5 := readTerms Certificates.Five.terms293_5

theorem identity293_5 : verify c293 B293 rays293_5 terms293_5 = true := by
  decide +kernel

theorem chart293_5 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_5 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_5 (by decide +kernel) (by decide +kernel) x hx h

def rays293_6 := readRays Certificates.Five.rays293_6
def terms293_6 := readTerms Certificates.Five.terms293_6

theorem identity293_6 : verify c293 B293 rays293_6 terms293_6 = true := by
  decide +kernel

theorem chart293_6 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_6 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_6 (by decide +kernel) (by decide +kernel) x hx h

def rays293_7 := readRays Certificates.Five.rays293_7
def terms293_7 := readTerms Certificates.Five.terms293_7

theorem identity293_7 : verify c293 B293 rays293_7 terms293_7 = true := by
  decide +kernel

theorem chart293_7 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_7 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_7 (by decide +kernel) (by decide +kernel) x hx h

def rays293_8 := readRays Certificates.Five.rays293_8
def terms293_8 := readTerms Certificates.Five.terms293_8

theorem identity293_8 : verify c293 B293 rays293_8 terms293_8 = true := by
  decide +kernel

theorem chart293_8 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_8 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_8 (by decide +kernel) (by decide +kernel) x hx h

def rays293_9 := readRays Certificates.Five.rays293_9
def terms293_9 := readTerms Certificates.Five.terms293_9

theorem identity293_9 : verify c293 B293 rays293_9 terms293_9 = true := by
  decide +kernel

theorem chart293_9 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays293_9 edges293) :
    Solves c293 B293 q :=
  solve hq hp _ _ identity293_9 (by decide +kernel) (by decide +kernel) x hx h

theorem solve293 {q : V → V → ℝ} (hq : Balanced (graph edges293) q)
    (hp : ∀ a b, graph edges293 a b → 0 < q a b) :
    Solves c293 B293 q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 4 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 4 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 4 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 0 := hp _ _ (by decide +kernel)
  rcases le_total (q 2 3) (q 0 2) with h | h
  · rcases le_total (q 1 2) (q 1 3) with ha | ha
    · rcases le_total (q 1 2) (q 2 3) with hal | hal
      · let x : X := tuple4 (q 1 2) (q 1 3 - q 1 2) (q 2 3 - q 1 2) (q 0 2 - q 2 3)
        apply chart293_0 hq hp x
        · intro k
          fin_cases k <;> simp [x, tuple4] <;> linarith
        · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))) ∧
            q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0))) ∧
            q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
            q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
            q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
            q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
            q 0 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
            q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0)) ∧ True
          simp [x, Mon.eval, tuple4]
          repeat' apply And.intro
          all_goals linarith only [h0,h1,h2,h3]
      let x : X := tuple4 (q 1 2 - q 2 3) (q 1 3 - q 1 2) (q 2 3) (q 0 2 - q 2 3)
      apply chart293_1 hq hp x
      · intro k
        fin_cases k <;> simp [x, tuple4] <;> linarith
      · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))))) ∧
          q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0))) ∧
          q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
          q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
          q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
          q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
          q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
          q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)))) ∧ True
        simp [x, Mon.eval, tuple4]
        repeat' apply And.intro
        all_goals linarith only [h0,h1,h2,h3]
    rcases le_total (q 1 3) (q 2 3) with har | har
    · rcases le_total (q 1 2 - q 1 3) (q 1 3) with harl | harl
      · let x : X := tuple4 (q 1 2 - q 1 3) (q 1 3 + q 1 3 - q 1 2) (q 2 3 - q 1 3) (q 0 2 - q 2 3)
        apply chart293_2 hq hp x
        · intro k
          fin_cases k <;> simp [x, tuple4] <;> linarith
        · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))))))) ∧
            q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)))) ∧
            q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
            q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
            q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
            q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0)) ∧
            q 0 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
            q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0)))) ∧ True
          simp [x, Mon.eval, tuple4]
          repeat' apply And.intro
          all_goals linarith only [h0,h1,h2,h3]
      rcases le_total (q 1 2 - q 1 3 - q 1 3) (q 2 3 - q 1 3) with harlr | harlr
      · let x : X := tuple4 (q 1 2 - q 1 3 - q 1 3) (q 1 3) (q 1 3 + q 2 3 - q 1 2) (q 0 2 - q 2 3)
        apply chart293_3 hq hp x
        · intro k
          fin_cases k <;> simp [x, tuple4] <;> linarith
        · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))) ∧
            q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0))) ∧
            q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
            q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
            q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
            q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0)) ∧
            q 0 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
            q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0))) ∧ True
          simp [x, Mon.eval, tuple4]
          repeat' apply And.intro
          all_goals linarith only [h0,h1,h2,h3]
      let x : X := tuple4 (q 1 2 - q 1 3 - q 2 3) (q 1 3) (q 2 3 - q 1 3) (q 0 2 - q 2 3)
      apply chart293_4 hq hp x
      · intro k
        fin_cases k <;> simp [x, tuple4] <;> linarith
      · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))) ∧
          q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
          q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
          q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
          q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
          q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0))) ∧
          q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
          q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)))) ∧ True
        simp [x, Mon.eval, tuple4]
        repeat' apply And.intro
        all_goals linarith only [h0,h1,h2,h3]
    rcases le_total (q 1 2 - q 1 3) (q 0 2 - q 2 3) with harr | harr
    · let x : X := tuple4 (q 1 2 - q 1 3) (q 1 3 - q 2 3) (q 2 3) (q 0 2 + q 1 3 - q 1 2 - q 2 3)
      apply chart293_5 hq hp x
      · intro k
        fin_cases k <;> simp [x, tuple4] <;> linarith
      · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))) ∧
          q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
          q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
          q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
          q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
          q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
          q 0 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
          q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)))) ∧ True
        simp [x, Mon.eval, tuple4]
        repeat' apply And.intro
        all_goals linarith only [h0,h1,h2,h3]
    rcases le_total (q 1 3 - q 2 3) (q 0 2 - q 2 3) with harrr | harrr
    · let x : X := tuple4 (q 1 2 + q 2 3 - q 0 2 - q 1 3) (q 1 3 - q 2 3) (q 2 3) (q 0 2 - q 1 3)
      apply chart293_6 hq hp x
      · intro k
        fin_cases k <;> simp [x, tuple4] <;> linarith
      · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))))) ∧
          q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
          q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))))) ∧
          q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
          q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
          q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
          q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
          q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))))) ∧ True
        simp [x, Mon.eval, tuple4]
        repeat' apply And.intro
        all_goals linarith only [h0,h1,h2,h3]
    let x : X := tuple4 (q 1 2 + q 2 3 - q 0 2 - q 1 3) (q 1 3 - q 0 2) (q 2 3) (q 0 2 - q 2 3)
    apply chart293_7 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))))) ∧
        q 3 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
        q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))) ∧
        q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
        q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))))))) ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
  rcases le_total (q 2 4) (q 0 2) with ha | ha
  · let x : X := tuple4 (q 1 2 - q 2 4) (q 2 4) (q 1 3) (q 0 2 - q 2 4)
    apply chart293_8 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
        q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
        q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
        q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 2 - q 2 4) (q 2 4 - q 0 2) (q 1 3) (q 0 2)
  apply chart293_9 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)))) ∧
      q 3 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0)) ∧
      q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
