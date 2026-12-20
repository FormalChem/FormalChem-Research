import TailRemainder
import TailReduction

namespace RefinedBMV.Phase7H
open Phase5R3
open scoped ComplexOrder

theorem quinticClaims : QuinticClaims :=
  Newton.claims_of_tail (Newton.Sweep.stage_of_closed Newton.Sweep.all_closed)

theorem conjectureE_d3_all_n_5 (n : ℕ) (hn : 1 ≤ n) : RefinedBMV.ConjectureE 3 n 5 :=
  quinticClaims.1 n hn

theorem conjectureL_d3_all_n_5 (n : ℕ) (hn : 1 ≤ n) : RefinedBMV.ConjectureL 3 n 5 :=
  quinticClaims.2.1 n hn

theorem conjectureL_d3_5_all_n (n : ℕ) (hn : 1 ≤ n) : RefinedBMV.ConjectureL 3 5 n :=
  quinticClaims.2.2.1 n hn

theorem continuum_d3_m5 (H B : Mat 3) (hH : H.IsHermitian) (hB : B.PosSemidef) :
    0 ≤ continuousDefect 5 H B :=
  quinticClaims.2.2.2 H B hH hB

#print axioms quinticClaims
#print axioms conjectureE_d3_all_n_5
#print axioms conjectureL_d3_all_n_5
#print axioms conjectureL_d3_5_all_n
#print axioms continuum_d3_m5

end RefinedBMV.Phase7H
