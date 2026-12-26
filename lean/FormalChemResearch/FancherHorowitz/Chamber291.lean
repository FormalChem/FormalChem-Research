module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles6
public import FormalChemResearch.FancherHorowitz.Certificates.Weights6

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays291_0 := readRays Certificates.Five.rays291_0
def terms291_0 := readTerms Certificates.Five.terms291_0

theorem identity291_0 : verify c291 (vertices c291 f291) rays291_0 terms291_0 = true := by
  decide +kernel

theorem chart291_0 {q : V → V → ℝ} (hq : Balanced (graph edges291) q)
    (hp : ∀ a b, graph edges291 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays291_0 edges291) :
    Solves c291 (vertices c291 f291) q :=
  solve hq hp _ _ identity291_0 (by decide +kernel) (by decide +kernel) x hx h

def rays291_1 := readRays Certificates.Five.rays291_1
def terms291_1 := readTerms Certificates.Five.terms291_1

theorem identity291_1 : verify c291 (vertices c291 f291) rays291_1 terms291_1 = true := by
  decide +kernel

theorem chart291_1 {q : V → V → ℝ} (hq : Balanced (graph edges291) q)
    (hp : ∀ a b, graph edges291 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays291_1 edges291) :
    Solves c291 (vertices c291 f291) q :=
  solve hq hp _ _ identity291_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve291 {q : V → V → ℝ} (hq : Balanced (graph edges291) q)
    (hp : ∀ a b, graph edges291 a b → 0 < q a b) :
    Solves c291 (vertices c291 f291) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 4 1 + (q 0 1 + 0) := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 2 3 + (q 1 3 + 0) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 1 := hp _ _ (by decide +kernel)
  rcases le_total (q 2 3) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 0 1) (q 2 3) (q 0 2 - q 2 3) (q 1 2)
    apply chart291_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 1 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
        q 2 4 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 1 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 1 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 0 1 - q 1 3) (q 1 3) (q 0 2) (q 2 4)
  apply chart291_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 1 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧
      q 2 4 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays292_0 := readRays Certificates.Five.rays292_0
def terms292_0 := readTerms Certificates.Five.terms292_0

theorem identity292_0 : verify c292 (vertices c292 f292) rays292_0 terms292_0 = true := by
  decide +kernel

theorem chart292_0 {q : V → V → ℝ} (hq : Balanced (graph edges292) q)
    (hp : ∀ a b, graph edges292 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays292_0 edges292) :
    Solves c292 (vertices c292 f292) q :=
  solve hq hp _ _ identity292_0 (by decide +kernel) (by decide +kernel) x hx h

def rays292_1 := readRays Certificates.Five.rays292_1
def terms292_1 := readTerms Certificates.Five.terms292_1

theorem identity292_1 : verify c292 (vertices c292 f292) rays292_1 terms292_1 = true := by
  decide +kernel

theorem chart292_1 {q : V → V → ℝ} (hq : Balanced (graph edges292) q)
    (hp : ∀ a b, graph edges292 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays292_1 edges292) :
    Solves c292 (vertices c292 f292) q :=
  solve hq hp _ _ identity292_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve292 {q : V → V → ℝ} (hq : Balanced (graph edges292) q)
    (hp : ∀ a b, graph edges292 a b → 0 < q a b) :
    Solves c292 (vertices c292 f292) q := by
  have h0 : q 0 2 + (q 0 1 + 0) = q 3 0 + 0 := balance hq (by decide +kernel) 0
  have h1 : q 1 3 + (q 1 2 + 0) = q 0 1 + 0 := balance hq (by decide +kernel) 1
  have h2 : q 2 4 + (q 2 3 + 0) = q 1 2 + (q 0 2 + 0) := balance hq (by decide +kernel) 2
  have h3 : q 3 0 + 0 = q 4 3 + (q 2 3 + (q 1 3 + 0)) := balance hq (by decide +kernel) 3
  have p0 : 0 < q 0 1 := hp _ _ (by decide +kernel)
  have p1 : 0 < q 0 2 := hp _ _ (by decide +kernel)
  have p2 : 0 < q 1 2 := hp _ _ (by decide +kernel)
  have p3 : 0 < q 1 3 := hp _ _ (by decide +kernel)
  have p4 : 0 < q 2 3 := hp _ _ (by decide +kernel)
  have p5 : 0 < q 2 4 := hp _ _ (by decide +kernel)
  have p6 : 0 < q 3 0 := hp _ _ (by decide +kernel)
  have p7 : 0 < q 4 3 := hp _ _ (by decide +kernel)
  rcases le_total (q 2 3) (q 0 2) with hcase0 | hcase0
  · let x : X := tuple4 (q 1 2) (q 1 3) (q 2 3) (q 0 2 - q 2 3)
    apply chart292_0 hq hp x
    · intro k
      fin_cases k <;> simp [x, tuple4] <;> linarith
    · change q 4 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
        q 2 4 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 2 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
        q 1 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
        q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + 0 ∧
        q 0 2 = Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
        q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧ True
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
  let x : X := tuple4 (q 1 2 - q 2 4) (q 2 4) (q 1 3) (q 0 2)
  apply chart292_1 hq hp x
  · intro k
    fin_cases k <;> simp [x, tuple4] <;> linarith
  · change q 4 3 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 3 0 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0))) ∧
      q 2 4 = Mon.eval ⟨0,1,0,0⟩ x + 0 ∧
      q 2 3 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,0,0,1⟩ x + 0) ∧
      q 1 3 = Mon.eval ⟨0,0,1,0⟩ x + 0 ∧
      q 1 2 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + 0) ∧
      q 0 2 = Mon.eval ⟨0,0,0,1⟩ x + 0 ∧
      q 0 1 = Mon.eval ⟨1,0,0,0⟩ x + (Mon.eval ⟨0,1,0,0⟩ x + (Mon.eval ⟨0,0,1,0⟩ x + 0)) ∧ True
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
