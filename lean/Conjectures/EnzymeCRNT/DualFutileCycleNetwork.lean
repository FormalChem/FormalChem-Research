import Mathlib.Tactic.LinearCombination
import Conjectures.EnzymeCRNT.VassenaGPlus16D
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace Conjectures.EnzymeCRNT.DualFutileCycleNetwork
open VassenaBoundary15D VassenaGPlus16D
noncomputable section

abbrev State := Fin 9 → ℝ
abbrev Flux := Fin 12 → ℝ
abbrev Reduced := Fin 6 → ℝ
abbrev Totals := Fin 3 → ℝ

/-- Rows A,B,C,E,F,U,V,X,Y. Columns are binding, release and catalysis
for each of A+E ⇌ U → B+E, B+E ⇌ V → C+E, C+F ⇌ X → B+F, B+F ⇌ Y → A+F. -/
def N : Matrix (Fin 9) (Fin 12) ℝ :=
  !![-1,1,0, 0,0,0, 0,0,0, 0,0,1;
      0,0,1, -1,1,0, 0,0,1, -1,1,0;
      0,0,0, 0,0,1, -1,1,0, 0,0,0;
      -1,1,1, -1,1,1, 0,0,0, 0,0,0;
      0,0,0, 0,0,0, -1,1,1, -1,1,1;
      1,-1,-1, 0,0,0, 0,0,0, 0,0,0;
      0,0,0, 1,-1,-1, 0,0,0, 0,0,0;
      0,0,0, 0,0,0, 1,-1,-1, 0,0,0;
      0,0,0, 0,0,0, 0,0,0, 1,-1,-1]

/-- Ordered reactant and product multisets in the species order of N. -/
def reactions : Fin 12 → List (Fin 9) × List (Fin 9) :=
  ![([0,3],[5]), ([5],[0,3]), ([5],[1,3]),
    ([1,3],[6]), ([6],[1,3]), ([6],[2,3]),
    ([2,4],[7]), ([7],[2,4]), ([7],[1,4]),
    ([1,4],[8]), ([8],[1,4]), ([8],[0,4])]

set_option maxHeartbeats 3000000 in
theorem stoichiometry (i : Fin 9) (j : Fin 12) :
    N i j = ((reactions j).2.count i : ℝ) - ((reactions j).1.count i : ℝ) := by
  fin_cases i <;> fin_cases j <;> norm_num [N, reactions, List.count_cons]

def ode (r : State → Flux) (x : State) : State := N.mulVec (r x)

def totals (x : State) : Totals :=
  ![x 0 + x 1 + x 2 + x 5 + x 6 + x 7 + x 8, x 3 + x 5 + x 6, x 4 + x 7 + x 8]

def project (x : State) : Reduced := ![x 0 + x 5, x 2 + x 7, x 5, x 6, x 8, x 7]

def liftState (s : Totals) (q : Reduced) : State :=
  ![q 0 - q 2, s 0 - q 0 - q 1 - q 3 - q 4, q 1 - q 5,
    s 1 - q 2 - q 3, s 2 - q 4 - q 5, q 2, q 3, q 5, q 4]

theorem coordinates (x : State) : liftState (totals x) (project x) = x := by
  funext i
  fin_cases i <;> simp [liftState, totals, project] <;> ring

theorem inverse_coordinates (s : Totals) (q : Reduced) :
    totals (liftState s q) = s ∧ project (liftState s q) = q := by
  constructor <;> funext i <;> fin_cases i <;> simp [liftState, totals, project] <;> ring

set_option maxHeartbeats 2000000 in
theorem conservation (r : State → Flux) (x : State) : totals (ode r x) = 0 := by
  funext i
  fin_cases i <;> simp [totals, ode, N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

def reduced (r : State → Flux) (s : Totals) (q : Reduced) :=
  project (ode r (liftState s q))

private theorem velocity (v : Flux) : project (N.mulVec v) =
    ![v 11 - v 2, v 5 - v 8, v 0 - v 1 - v 2, v 3 - v 4 - v 5,
      v 9 - v 10 - v 11, v 6 - v 7 - v 8] := by
  funext i
  fin_cases i <;> simp [project, N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

def response (p : VassenaParams) (d : State) : Flux :=
  ![p.a * d 0 + p.e1 * d 3, p.u2 * d 5, p.u3 * d 5,
    p.b4 * d 1 + p.e4 * d 3, p.v5 * d 6, p.v6 * d 6,
    p.c * d 2 + p.f7 * d 4, p.x8 * d 7, p.x9 * d 7,
    p.b10 * d 1 + p.f10 * d 4, p.y11 * d 8, p.y12 * d 8]

/-- Reactant partials of the twelve rates before imposing conservation. -/
def HasResponse (r : State → Flux) (x : State) (p : VassenaParams) : Prop :=
  ∀ d : State, ∀ i, HasDerivAt (fun t : ℝ => r (x + t • d) i) (response p d i) 0

/-- Coordinate partial derivatives at fixed totals, in order Q₁,Q₂,U,V,Y,X. -/
def jacobian (r : State → Flux) (x : State) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => deriv (fun t : ℝ =>
    reduced r (totals x) (project x + t • Pi.single j 1) i) 0

private theorem affine (x : State) (d : Reduced) (t : ℝ) :
    liftState (totals x) (project x + t • d) = x + t • liftState 0 d := by
  funext i
  fin_cases i <;> simp [liftState, totals, project] <;> ring

set_option maxHeartbeats 2000000 in
theorem reduced_derivative {r : State → Flux} {x : State} {p : VassenaParams}
    (h : HasResponse r x p) (d : Reduced) (i : Fin 6) :
    HasDerivAt (fun t : ℝ => reduced r (totals x) (project x + t • d) i)
      ((G_red p).mulVec d i) 0 := by
  have H := h (liftState 0 d)
  simp only [reduced, ode, affine, velocity]
  fin_cases i
  · convert (H 11).sub (H 2) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring
  · convert (H 5).sub (H 8) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring
  · convert ((H 0).sub (H 1)).sub (H 2) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring
  · convert ((H 3).sub (H 4)).sub (H 5) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring
  · convert ((H 9).sub (H 10)).sub (H 11) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring
  · convert ((H 6).sub (H 7)).sub (H 8) using 1 <;> (try rfl)
    simp [G_red, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, response, liftState]
    ring

theorem jacobian_eq {r : State → Flux} {x : State} {p : VassenaParams}
    (h : HasResponse r x p) : jacobian r x = G_red p := by
  ext i j
  exact (reduced_derivative h (Pi.single j 1) i).deriv.trans
    (by rw [Matrix.mulVec_single_one]; rfl)

def massAction (k : Flux) (x : State) : Flux :=
  ![k 0 * x 0 * x 3, k 1 * x 5, k 2 * x 5, k 3 * x 1 * x 3, k 4 * x 6, k 5 * x 6,
    k 6 * x 2 * x 4, k 7 * x 7, k 8 * x 7, k 9 * x 1 * x 4, k 10 * x 8, k 11 * x 8]

theorem mass_flux (k : Flux) (x : State) (j : Fin 12) :
    massAction k x j = k j * ((reactions j).1.map x).prod := by
  fin_cases j <;> simp [massAction, reactions, mul_assoc]

def partials (k : Flux) (x : State) : VassenaParams :=
  ⟨k 0 * x 3, k 3 * x 3, k 9 * x 4, k 6 * x 4, k 0 * x 0, k 3 * x 1,
   k 6 * x 2, k 9 * x 1, k 1, k 2, k 4, k 5, k 7, k 8, k 10, k 11⟩

private theorem component (x d : State) (i : Fin 9) :
    HasDerivAt (fun t : ℝ => (x + t • d) i) (d i) 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i))

theorem mass_response (k : Flux) (x : State) : HasResponse (massAction k) x (partials k x) := by
  intro d i
  have H := component x d
  fin_cases i
  · convert ((H 0).const_mul (k 0)).mul (H 3) using 1 <;> (try rfl)
    simp [response, partials]
    ring
  · exact (H 5).const_mul (k 1)
  · exact (H 5).const_mul (k 2)
  · convert ((H 1).const_mul (k 3)).mul (H 3) using 1 <;> (try rfl)
    simp [response, partials]
    ring
  · exact (H 6).const_mul (k 4)
  · exact (H 6).const_mul (k 5)
  · convert ((H 2).const_mul (k 6)).mul (H 4) using 1 <;> (try rfl)
    simp [response, partials]
    ring
  · exact (H 7).const_mul (k 7)
  · exact (H 7).const_mul (k 8)
  · convert ((H 1).const_mul (k 9)).mul (H 4) using 1 <;> (try rfl)
    simp [response, partials]
    ring
  · exact (H 8).const_mul (k 10)
  · exact (H 8).const_mul (k 11)

theorem mass_jacobian (k : Flux) (x : State) :
    jacobian (massAction k) x = G_red (partials k x) :=
  jacobian_eq (mass_response k x)

theorem partials_positive {k : Flux} {x : State} (hk : ∀ i, 0 < k i) (hx : ∀ i, 0 < x i) :
    AllPositive (partials k x) := by
  constructor <;> simp only [partials] <;> first | apply mul_pos (hk _) (hx _) | apply hk

/-- The two steady-state constraints, with denominators cleared. -/
def compatible (p : VassenaParams) : Prop :=
  p.u3 * p.b4 * (p.y11 + p.y12) * p.e1 = p.y12 * p.e4 * (p.u2 + p.u3) * p.b10 ∧
  p.v6 * p.b4 * (p.x8 + p.x9) * p.f10 = p.x9 * p.f7 * (p.v5 + p.v6) * p.b10

theorem steady_constraints {k : Flux} {x : State} (h : ode (massAction k) x = 0) :
    compatible (partials k x) := by
  have hv := velocity (massAction k x)
  rw [← ode, h] at hv
  have H (i : Fin 6) := congrFun hv i
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  have h3 := H 3
  have h4 := H 4
  have h5 := H 5
  simp [project, massAction] at h0 h1 h2 h3 h4 h5
  simp only [compatible, partials]
  constructor
  · linear_combination k 3 * ((k 1 + k 2) * (k 10 + k 11) * h0 -
      k 2 * (k 10 + k 11) * h2 + k 11 * (k 1 + k 2) * h4)
  · linear_combination k 9 * (-(k 4 + k 5) * (k 7 + k 8) * h1 -
      k 5 * (k 7 + k 8) * h3 + k 8 * (k 4 + k 5) * h5)

set_option maxHeartbeats 3000000 in
/-- Set B = 1. All sixteen partials are free at a positive point.
The same witness is stationary exactly when the two balance equations hold. -/
theorem mass_realization (p : VassenaParams) (hp : AllPositive p) :
    ∃ (k : Flux) (x : State), (∀ i, 0 < k i) ∧ (∀ i, 0 < x i) ∧ partials k x = p ∧
      (ode (massAction k) x = 0 ↔ compatible p) := by
  let k : Flux := ![p.a * p.e4 / p.b4, p.u2, p.u3, p.e4, p.v5, p.v6,
    p.c * p.f10 / p.b10, p.x8, p.x9, p.f10, p.y11, p.y12]
  let x : State := ![p.e1 * p.b4 / (p.a * p.e4), 1, p.f7 * p.b10 / (p.c * p.f10),
    p.b4 / p.e4, p.b10 / p.f10, p.e1 * p.b4 / (p.e4 * (p.u2 + p.u3)),
    p.b4 / (p.v5 + p.v6), p.f7 * p.b10 / (p.f10 * (p.x8 + p.x9)),
    p.b10 / (p.y11 + p.y12)]
  obtain ⟨ha,hb,hd,hc,he,hg,hf,hh,hu,hi,hv,hj,hw,hl,hy,hm⟩ := hp
  have heq : partials k x = p := by
    simp [partials, k, x]
    congr 1 <;> field_simp
  refine ⟨k, x, ?_, ?_, heq, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [k] <;> positivity
  · intro i
    fin_cases i <;> simp [x] <;> positivity
  · intro h
    rw [← heq]
    exact steady_constraints h
  · rintro ⟨h₁, h₂⟩
    have hz : project (ode (massAction k) x) = 0 := by
      rw [ode, velocity]
      funext i
      fin_cases i <;> simp [massAction, x, k] <;> field_simp
      all_goals first | ring1 | linear_combination h₁ | linear_combination -h₁ |
        linear_combination h₂
    rw [← coordinates (ode _ _), conservation, hz]
    funext i
    fin_cases i <;> simp [liftState]

theorem mass_steady_iff (p : VassenaParams) (hp : AllPositive p) :
    (∃ (k : Flux) (x : State), (∀ i, 0 < k i) ∧ (∀ i, 0 < x i) ∧
      partials k x = p ∧ ode (massAction k) x = 0) ↔ compatible p := by
  constructor
  · rintro ⟨k,x,_,_,rfl,h⟩
    exact steady_constraints h
  · intro h
    obtain ⟨k,x,hk,hx,he,hs⟩ := mass_realization p hp
    exact ⟨k,x,hk,hx,he,hs.mpr h⟩

private def bindRate (a b u v : ℝ) := 2 * u ^ (a / 2) * v ^ (b / 2)
private def slope (a u : ℝ) := a * u ^ (a - 1)
private def firstSlope (a b u v : ℝ) := a * u ^ (a / 2 - 1) * v ^ (b / 2)

/-- General kinetics witness. Each binding flux is two at unit concentrations,
and splits into unit release and unit catalytic flux. -/
def powerRates (p : VassenaParams) (x : State) : Flux :=
  ![bindRate p.a p.e1 (x 0) (x 3), x 5 ^ p.u2, x 5 ^ p.u3,
    bindRate p.b4 p.e4 (x 1) (x 3), x 6 ^ p.v5, x 6 ^ p.v6,
    bindRate p.c p.f7 (x 2) (x 4), x 7 ^ p.x8, x 7 ^ p.x9,
    bindRate p.b10 p.f10 (x 1) (x 4), x 8 ^ p.y11, x 8 ^ p.y12]

private def powerPartials (p : VassenaParams) (x : State) : VassenaParams :=
  ⟨firstSlope p.a p.e1 (x 0) (x 3), firstSlope p.b4 p.e4 (x 1) (x 3),
   firstSlope p.b10 p.f10 (x 1) (x 4), firstSlope p.c p.f7 (x 2) (x 4),
   firstSlope p.e1 p.a (x 3) (x 0), firstSlope p.e4 p.b4 (x 3) (x 1),
   firstSlope p.f7 p.c (x 4) (x 2), firstSlope p.f10 p.b10 (x 4) (x 1),
   slope p.u2 (x 5), slope p.u3 (x 5), slope p.v5 (x 6), slope p.v6 (x 6),
   slope p.x8 (x 7), slope p.x9 (x 7), slope p.y11 (x 8), slope p.y12 (x 8)⟩

private theorem power_response (p : VassenaParams) (x : State) (hx : ∀ i, 0 < x i) :
    HasResponse (powerRates p) x (powerPartials p x) := by
  intro d i
  have H (j : Fin 9) (a : ℝ) :
      HasDerivAt (fun t : ℝ => (x + t • d) j ^ a) (slope a (x j) * d j) 0 := by
    convert (component x d j).rpow_const (p := a) (Or.inl (by simpa using (hx j).ne')) using 1
    simp [slope]
    ring
  have B (j l : Fin 9) (a b : ℝ) :
      HasDerivAt (fun t : ℝ => bindRate a b ((x + t • d) j) ((x + t • d) l))
        (firstSlope a b (x j) (x l) * d j + firstSlope b a (x l) (x j) * d l) 0 := by
    convert ((H j (a / 2)).const_mul 2).mul (H l (b / 2)) using 1 <;> (try rfl)
    simp [firstSlope, slope]
    ring
  fin_cases i
  · exact B 0 3 p.a p.e1
  · exact H 5 p.u2
  · exact H 5 p.u3
  · exact B 1 3 p.b4 p.e4
  · exact H 6 p.v5
  · exact H 6 p.v6
  · exact B 2 4 p.c p.f7
  · exact H 7 p.x8
  · exact H 7 p.x9
  · exact B 1 4 p.b10 p.f10
  · exact H 8 p.y11
  · exact H 8 p.y12

/-- Strictly positive fluxes and strictly positive reactant partials on the
positive orthant. Nonreactant partials vanish by the form of response. -/
def MonotoneRates (r : State → Flux) : Prop :=
  ∀ x : State, (∀ i, 0 < x i) → (∀ i, 0 < r x i) ∧
    ∃ p, AllPositive p ∧ HasResponse r x p

theorem monotone_realization (p : VassenaParams) (hp : AllPositive p) :
    MonotoneRates (powerRates p) ∧ ode (powerRates p) 1 = 0 ∧
      HasResponse (powerRates p) 1 p ∧ jacobian (powerRates p) 1 = G_red p := by
  have h := power_response p 1 (by simp)
  have he : powerPartials p 1 = p := by simp [powerPartials, firstSlope, slope]
  rw [he] at h
  refine ⟨?_, ?_, h, jacobian_eq h⟩
  · intro x hx
    obtain ⟨ha,hb,hd,hc,he₁,hg,hf,hh,hu,hi,hv,hj,hw,hl,hy,hm⟩ := hp
    have hu' := hx 0
    have hv' := hx 1
    have hw' := hx 2
    have he' := hx 3
    have hf' := hx 4
    have hU := hx 5
    have hV := hx 6
    have hX := hx 7
    have hY := hx 8
    refine ⟨?_, powerPartials p x, ?_, power_response p x hx⟩
    · intro i
      fin_cases i <;> simp [powerRates, bindRate] <;> positivity
    · constructor <;> simp only [powerPartials, firstSlope, slope] <;> positivity
  · funext i
    fin_cases i <;> norm_num [ode, N, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      powerRates, bindRate]

theorem mass_steady_not_surjective :
    ∃ p, AllPositive p ∧ ¬ ∃ (k : Flux) (x : State), (∀ i, 0 < k i) ∧
      (∀ i, 0 < x i) ∧ partials k x = p ∧ ode (massAction k) x = 0 := by
  let p : VassenaParams := ⟨1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1⟩
  have hp : AllPositive p := by constructor <;> norm_num [p]
  refine ⟨p, hp, ?_⟩
  rw [mass_steady_iff p hp]
  norm_num [compatible, p]

end
end Conjectures.EnzymeCRNT.DualFutileCycleNetwork
