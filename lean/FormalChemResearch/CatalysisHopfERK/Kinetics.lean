module

public import FormalChemResearch.CatalysisHopfERK.VelocityFull
public import FormalChemResearch.CatalysisHopfERK.VelocityKonZero

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

/-- Inactive rebinding is represented only in the auxiliary 18-coordinate calculation. -/
def insertZero (k : Rates (Fin 17)) : Rates (Fin 18) :=
  ![k 0,k 1,k 2,k 3,0,k 4,k 5,k 6,k 7,k 8,k 9,k 10,k 11,k 12,k 13,k 14,k 15,k 16]

theorem delete_rebinding (k : Rates (Fin 17)) :
    erkKonZeroNet.massActionVF k = erkFullNet.massActionVF (insertZero k) := by
  funext x
  rw [velocityFull, velocityKonZero]
  simp [insertZero]

/-- Nine independent flux balances, without division by any kinetic parameter. -/
structure Balance (k : Rates (Fin 18)) (x : State) : Prop where
  bindF : k 6 * x 11 * x 2 = (k 7 + k 8) * x 3
  bind01 : k 15 * x 8 * x 2 = (k 16 + k 17) * x 5
  bind10 : k 13 * x 9 * x 1 = (k 12 + k 14) * x 7
  bindE : k 0 * x 0 * x 1 = (k 1 + k 2) * x 10
  offE : k 5 * x 6 = k 4 * x 8 * x 1 + k 17 * x 5
  offF : k 11 * x 4 = k 10 * x 9 * x 2 + k 14 * x 7
  catF : k 8 * x 3 = k 9 * x 4 + k 14 * x 7
  catE : k 2 * x 10 = k 17 * x 5 + k 3 * x 6
  transfer : k 3 * x 6 = k 9 * x 4

theorem stationary_iff (k : Rates (Fin 18)) (x : State) :
    erkFullNet.massActionVF k x = 0 ↔ Balance k x := by
  rw [velocityFull]
  constructor
  · intro h
    have e3 := congrFun h 3
    have e4 := congrFun h 4
    have e5 := congrFun h 5
    have e6 := congrFun h 6
    have e7 := congrFun h 7
    have e8 := congrFun h 8
    have e9 := congrFun h 9
    have e10 := congrFun h 10
    have e11 := congrFun h 11

    norm_num at e3 e4 e5 e6 e7 e8 e9 e10 e11
    constructor <;> linarith
  · rintro ⟨a,b,c,d,e,f,g,h,j⟩
    funext i
    fin_cases i <;> norm_num <;> linarith

theorem stationary_iff_deleted (k : Rates (Fin 17)) (x : State) :
    erkKonZeroNet.massActionVF k x = 0 ↔ Balance (insertZero k) x := by
  rw [delete_rebinding, stationary_iff]

end CatalysisHopfERK.ERK
