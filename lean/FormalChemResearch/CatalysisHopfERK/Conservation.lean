module

public import FormalChemResearch.CatalysisHopfERK.CompatFull
public import FormalChemResearch.CatalysisHopfERK.CompatKonZero
public import FormalChem.Dynamics.GlobalAttractor

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open FormalChem.Dynamics.GlobalAttractor.Persistence Chemlib.Dynamics

def weights (a b c : ℝ) : State :=
  ![a,b,c,a+c,a+c,a+c,a+b,a+b,a,a,a+b,a]

theorem weighted_sum (a b c : ℝ) (x : State) :
    ∑ i, weights a b c i * x i =
      a * (totals x).1 + b * (totals x).2.1 + c * (totals x).2.2 := by
  simp [weights, totals, Fin.sum_univ_succ]
  ring

theorem positive_weights : IsPos (weights 1 1 1) := by
  intro i
  fin_cases i <;> norm_num [weights]

theorem conservedFull (a b c : ℝ) : IsConservationLaw erkFullNet (weights a b c) := by
  intro r
  fin_cases r <;> norm_num [weights, Fin.sum_univ_succ, ReactionNetwork.rxnVec,
    erkFullNet, complexes]

theorem classFull (x y : State) :
    x - y ∈ erkFullNet.stoichSubspace ↔ totals x = totals y := by
  refine ⟨fun h => ?_, compatFull x y⟩
  have eq := fun a b c => conservation_on_class (conservedFull a b c) h
  simp only [weighted_sum] at eq
  exact Prod.ext (by simpa using eq 1 0 0)
    (Prod.ext (by simpa using eq 0 1 0) (by simpa using eq 0 0 1))

theorem boundedFull {k : Rates (Fin 18)} {a : State} {x : ℝ → State}
    (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (erkFullNet.massActionVF k) a x) :
    Bornology.IsBounded (x '' Set.Ici 0) :=
  bounded_of_positive_conservation (conservedFull 1 1 1) positive_weights hk ha hx

theorem conservedKonZero (a b c : ℝ) : IsConservationLaw erkKonZeroNet (weights a b c) := by
  intro r
  fin_cases r <;> norm_num [weights, Fin.sum_univ_succ, ReactionNetwork.rxnVec,
    erkKonZeroNet, complexes]

theorem classKonZero (x y : State) :
    x - y ∈ erkKonZeroNet.stoichSubspace ↔ totals x = totals y := by
  refine ⟨fun h => ?_, compatKonZero x y⟩
  have eq := fun a b c => conservation_on_class (conservedKonZero a b c) h
  simp only [weighted_sum] at eq
  exact Prod.ext (by simpa using eq 1 0 0)
    (Prod.ext (by simpa using eq 0 1 0) (by simpa using eq 0 0 1))

theorem boundedKonZero {k : Rates (Fin 17)} {a : State} {x : ℝ → State}
    (hk : PosRates k) (ha : IsPos a)
    (hx : IsGlobalForwardSolution (erkKonZeroNet.massActionVF k) a x) :
    Bornology.IsBounded (x '' Set.Ici 0) :=
  bounded_of_positive_conservation (conservedKonZero 1 1 1) positive_weights hk ha hx

end CatalysisHopfERK.ERK
