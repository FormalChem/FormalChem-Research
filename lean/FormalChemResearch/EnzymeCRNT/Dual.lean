module

public import FormalChemResearch.EnzymeCRNT.Networks

@[expose] public section
noncomputable section
namespace FormalChemResearch.EnzymeCRNT.Dual
open Chemlib.Kinetics

abbrev State := Fin 9 → ℝ
abbrev Flux := Fin 12 → ℝ
abbrev Reduced := Fin 6 → ℝ
abbrev Totals := Fin 3 → ℝ

-- A+E, U, B+E, V, C+E, C+F, X, B+F, Y, A+F
def network : ReactionNetwork (Fin 9) (Fin 10) (Fin 12) where
  complexVec := ![![1,0,0,1,0,0,0,0,0], ![0,0,0,0,0,1,0,0,0],
    ![0,1,0,1,0,0,0,0,0], ![0,0,0,0,0,0,1,0,0], ![0,0,1,1,0,0,0,0,0],
    ![0,0,1,0,1,0,0,0,0], ![0,0,0,0,0,0,0,1,0], ![0,1,0,0,1,0,0,0,0],
    ![0,0,0,0,0,0,0,0,1], ![1,0,0,0,1,0,0,0,0]]
  source := ![0,1,1,2,3,3,5,6,6,7,8,8]
  target := ![1,0,2,3,2,4,6,5,7,8,7,9]

def DualFutileCycleNetwork (k : Flux) (hk : PosRates k) : RatedNetwork (Fin 9) 10 12 :=
  ⟨network, k, hk⟩

def production (v : Flux) : State :=
  ![v 1 + v 11 - v 0, v 2 + v 4 + v 8 + v 10 - v 3 - v 9,
    v 5 + v 7 - v 6, v 1 + v 2 + v 4 + v 5 - v 0 - v 3,
    v 7 + v 8 + v 10 + v 11 - v 6 - v 9, v 0 - v 1 - v 2,
    v 3 - v 4 - v 5, v 6 - v 7 - v 8, v 9 - v 10 - v 11]

set_option maxHeartbeats 1000000 in
theorem stoichiometry (v : Flux) :
    production v = ∑ j, v j • network.rxnVec j := by
  funext i
  fin_cases i <;> norm_num [production, Finset.sum_apply, Fin.sum_univ_succ,
    ReactionNetwork.rxnVec, network] <;> ring

def ode (f : State → Flux) (x : State) := production (f x)

def totals (x : State) : Totals :=
  ![x 0 + x 1 + x 2 + x 5 + x 6 + x 7 + x 8, x 3 + x 5 + x 6, x 4 + x 7 + x 8]

def project (x : State) : Reduced := ![x 0 + x 5, x 2 + x 7, x 5, x 6, x 8, x 7]

def liftState (t : Totals) (q : Reduced) : State :=
  ![q 0 - q 2, t 0 - q 0 - q 1 - q 3 - q 4, q 1 - q 5,
    t 1 - q 2 - q 3, t 2 - q 4 - q 5, q 2, q 3, q 5, q 4]

theorem conservation (f : State → Flux) (x : State) : totals (ode f x) = 0 := by
  funext i
  fin_cases i <;> norm_num [totals, ode, production] <;> ring

theorem coordinates (x : State) : liftState (totals x) (project x) = x := by
  funext i
  fin_cases i <;> norm_num [liftState, totals, project] <;> ring

theorem inverse_coordinates (t : Totals) (q : Reduced) :
    totals (liftState t q) = t ∧ project (liftState t q) = q := by
  constructor <;> funext i <;> fin_cases i <;> norm_num [totals, project, liftState] <;> ring

def massAction (k : Flux) (x : State) : Flux :=
  fun j => k j * monomial (network.complexVec (network.source j)) x

theorem mass_field (k : Flux) : ode (massAction k) = network.massActionVF k := by
  funext x
  rw [ode, stoichiometry, ReactionNetwork.massActionVF_eq_sum]
  rfl

theorem mass_flux (k : Flux) (x : State) : massAction k x =
    ![k 0 * (x 0 * x 3), k 1 * x 5, k 2 * x 5, k 3 * (x 1 * x 3),
      k 4 * x 6, k 5 * x 6, k 6 * (x 2 * x 4), k 7 * x 7, k 8 * x 7,
      k 9 * (x 1 * x 4), k 10 * x 8, k 11 * x 8] := by
  funext i
  fin_cases i <;> norm_num [massAction, network, monomial, Fin.prod_univ_succ]
