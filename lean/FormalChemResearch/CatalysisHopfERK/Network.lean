module

public import Chemlib.Kinetics.ReactionNetworkInstances
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

abbrev State := Fin 12 → ℝ

def totals (x : State) : ℝ × ℝ × ℝ :=
  (x 0 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11,
   x 1 + x 6 + x 7 + x 10, x 2 + x 3 + x 4 + x 5)

def complexes : Fin 14 → Fin 12 → ℕ :=
  ![![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0]]

def erkFullNet : ReactionNetwork (Fin 12) (Fin 14) (Fin 18) where
  complexVec := complexes
  source := ![0, 1, 1, 2, 4, 2, 5, 6, 6, 7, 9, 7, 10, 11, 10, 13, 12, 12]
  target := ![1, 0, 2, 3, 2, 4, 6, 5, 7, 8, 7, 9, 11, 10, 3, 12, 13, 8]

def ratedFull (k : Rates (Fin 18)) (hk : PosRates k) : RatedNetwork (Fin 12) 14 18 :=
  ⟨erkFullNet, k, hk⟩

theorem fluxFull (k : Rates (Fin 18)) (hk : PosRates k) (x : State) :
    ReactionNetworkSystem.netFlux (ratedFull k hk) x = erkFullNet.massActionVF k x :=
  ReactionNetworkSystem.netFlux_massAction _ _

def erkKonZeroNet : ReactionNetwork (Fin 12) (Fin 14) (Fin 17) where
  complexVec := complexes
  source := ![0, 1, 1, 2, 2, 5, 6, 6, 7, 9, 7, 10, 11, 10, 13, 12, 12]
  target := ![1, 0, 2, 3, 4, 6, 5, 7, 8, 7, 9, 11, 10, 3, 12, 13, 8]

def ratedKonZero (k : Rates (Fin 17)) (hk : PosRates k) : RatedNetwork (Fin 12) 14 17 :=
  ⟨erkKonZeroNet, k, hk⟩

theorem fluxKonZero (k : Rates (Fin 17)) (hk : PosRates k) (x : State) :
    ReactionNetworkSystem.netFlux (ratedKonZero k hk) x = erkKonZeroNet.massActionVF k x :=
  ReactionNetworkSystem.netFlux_massAction _ _

end CatalysisHopfERK.ERK
