module

public import FormalChemResearch.FancherHorowitz.DecodeFlow
public import FormalChemResearch.FancherHorowitz.Profiles3
public import FormalChemResearch.FancherHorowitz.Certificates.Weights3

/- Proof arguments translated from the archived monograph. -/
@[expose] public section
namespace FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
set_option maxRecDepth 8000
set_option maxHeartbeats 13000000
noncomputable section

def rays231_0 := readRays Certificates.Five.rays231_0
def terms231_0 := readTerms Certificates.Five.terms231_0

theorem identity231_0 : verify c231 (vertices c231 f231) rays231_0 terms231_0 = true := by
  decide +kernel

theorem chart231_0 {q : V → V → ℝ} (hq : Balanced (graph edges231) q)
    (hp : ∀ a b, graph edges231 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays231_0 edges231) :
    Solves c231 (vertices c231 f231) q :=
  solve hq hp _ _ identity231_0 (by decide +kernel) (by decide +kernel) x hx h

def rays231_1 := readRays Certificates.Five.rays231_1
def terms231_1 := readTerms Certificates.Five.terms231_1

theorem identity231_1 : verify c231 (vertices c231 f231) rays231_1 terms231_1 = true := by
  decide +kernel

theorem chart231_1 {q : V → V → ℝ} (hq : Balanced (graph edges231) q)
    (hp : ∀ a b, graph edges231 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays231_1 edges231) :
    Solves c231 (vertices c231 f231) q :=
  solve hq hp _ _ identity231_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve231 {q : V → V → ℝ} (hq : Balanced (graph edges231) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays236_0 := readRays Certificates.Five.rays236_0
def terms236_0 := readTerms Certificates.Five.terms236_0

theorem identity236_0 : verify c236 (vertices c236 f236) rays236_0 terms236_0 = true := by
  decide +kernel

theorem chart236_0 {q : V → V → ℝ} (hq : Balanced (graph edges236) q)
    (hp : ∀ a b, graph edges236 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays236_0 edges236) :
    Solves c236 (vertices c236 f236) q :=
  solve hq hp _ _ identity236_0 (by decide +kernel) (by decide +kernel) x hx h

def rays236_1 := readRays Certificates.Five.rays236_1
def terms236_1 := readTerms Certificates.Five.terms236_1

theorem identity236_1 : verify c236 (vertices c236 f236) rays236_1 terms236_1 = true := by
  decide +kernel

theorem chart236_1 {q : V → V → ℝ} (hq : Balanced (graph edges236) q)
    (hp : ∀ a b, graph edges236 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays236_1 edges236) :
    Solves c236 (vertices c236 f236) q :=
  solve hq hp _ _ identity236_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve236 {q : V → V → ℝ} (hq : Balanced (graph edges236) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays239_0 := readRays Certificates.Five.rays239_0
def terms239_0 := readTerms Certificates.Five.terms239_0

theorem identity239_0 : verify c239 (vertices c239 f239) rays239_0 terms239_0 = true := by
  decide +kernel

theorem chart239_0 {q : V → V → ℝ} (hq : Balanced (graph edges239) q)
    (hp : ∀ a b, graph edges239 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays239_0 edges239) :
    Solves c239 (vertices c239 f239) q :=
  solve hq hp _ _ identity239_0 (by decide +kernel) (by decide +kernel) x hx h

def rays239_1 := readRays Certificates.Five.rays239_1
def terms239_1 := readTerms Certificates.Five.terms239_1

theorem identity239_1 : verify c239 (vertices c239 f239) rays239_1 terms239_1 = true := by
  decide +kernel

theorem chart239_1 {q : V → V → ℝ} (hq : Balanced (graph edges239) q)
    (hp : ∀ a b, graph edges239 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays239_1 edges239) :
    Solves c239 (vertices c239 f239) q :=
  solve hq hp _ _ identity239_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve239 {q : V → V → ℝ} (hq : Balanced (graph edges239) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays244_0 := readRays Certificates.Five.rays244_0
def terms244_0 := readTerms Certificates.Five.terms244_0

theorem identity244_0 : verify c244 (vertices c244 f244) rays244_0 terms244_0 = true := by
  decide +kernel

theorem chart244_0 {q : V → V → ℝ} (hq : Balanced (graph edges244) q)
    (hp : ∀ a b, graph edges244 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays244_0 edges244) :
    Solves c244 (vertices c244 f244) q :=
  solve hq hp _ _ identity244_0 (by decide +kernel) (by decide +kernel) x hx h

def rays244_1 := readRays Certificates.Five.rays244_1
def terms244_1 := readTerms Certificates.Five.terms244_1

theorem identity244_1 : verify c244 (vertices c244 f244) rays244_1 terms244_1 = true := by
  decide +kernel

theorem chart244_1 {q : V → V → ℝ} (hq : Balanced (graph edges244) q)
    (hp : ∀ a b, graph edges244 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays244_1 edges244) :
    Solves c244 (vertices c244 f244) q :=
  solve hq hp _ _ identity244_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve244 {q : V → V → ℝ} (hq : Balanced (graph edges244) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays251_0 := readRays Certificates.Five.rays251_0
def terms251_0 := readTerms Certificates.Five.terms251_0

theorem identity251_0 : verify c251 (vertices c251 f251) rays251_0 terms251_0 = true := by
  decide +kernel

theorem chart251_0 {q : V → V → ℝ} (hq : Balanced (graph edges251) q)
    (hp : ∀ a b, graph edges251 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays251_0 edges251) :
    Solves c251 (vertices c251 f251) q :=
  solve hq hp _ _ identity251_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve251 {q : V → V → ℝ} (hq : Balanced (graph edges251) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays252_0 := readRays Certificates.Five.rays252_0
def terms252_0 := readTerms Certificates.Five.terms252_0

theorem identity252_0 : verify c252 (vertices c252 f252) rays252_0 terms252_0 = true := by
  decide +kernel

theorem chart252_0 {q : V → V → ℝ} (hq : Balanced (graph edges252) q)
    (hp : ∀ a b, graph edges252 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays252_0 edges252) :
    Solves c252 (vertices c252 f252) q :=
  solve hq hp _ _ identity252_0 (by decide +kernel) (by decide +kernel) x hx h

theorem solve252 {q : V → V → ℝ} (hq : Balanced (graph edges252) q)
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

def rays253_0 := readRays Certificates.Five.rays253_0
def terms253_0 := readTerms Certificates.Five.terms253_0

theorem identity253_0 : verify c253 (vertices c253 f253) rays253_0 terms253_0 = true := by
  decide +kernel

theorem chart253_0 {q : V → V → ℝ} (hq : Balanced (graph edges253) q)
    (hp : ∀ a b, graph edges253 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays253_0 edges253) :
    Solves c253 (vertices c253 f253) q :=
  solve hq hp _ _ identity253_0 (by decide +kernel) (by decide +kernel) x hx h

def rays253_1 := readRays Certificates.Five.rays253_1
def terms253_1 := readTerms Certificates.Five.terms253_1

theorem identity253_1 : verify c253 (vertices c253 f253) rays253_1 terms253_1 = true := by
  decide +kernel

theorem chart253_1 {q : V → V → ℝ} (hq : Balanced (graph edges253) q)
    (hp : ∀ a b, graph edges253 a b → 0 < q a b) (x : X)
    (hx : ∀ k, 0 ≤ x k) (h : Fits q x rays253_1 edges253) :
    Solves c253 (vertices c253 f253) q :=
  solve hq hp _ _ identity253_1 (by decide +kernel) (by decide +kernel) x hx h

theorem solve253 {q : V → V → ℝ} (hq : Balanced (graph edges253) q)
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
      simp [x, Mon.eval, tuple4]
      repeat' apply And.intro
      all_goals linarith only [h0,h1,h2,h3]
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
    simp [x, Mon.eval, tuple4]
    repeat' apply And.intro
    all_goals linarith only [h0,h1,h2,h3]

end

end FormalChemResearch.FancherHorowitz.FiniteGraph.OrderFive
