module

public import FormalChemResearch.CatalysisHopfERK.Jacobian

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

open CatalysisHopfERK.FeliuKaihnsa

def liftTangent (v : Nine → ℝ) : State :=
  ![-(v 0+v 1+v 2+v 3+v 4+v 5+v 6+v 7+v 8), -(v 3+v 4+v 7),-(v 0+v 1+v 2),
    v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8]

def restrictTangent (x : State) (i : Nine) := x (Fin.ofNat 12 (i.val+3))

theorem lift_single (j : Nine) : liftTangent (Pi.single j 1) = directions j := by
  funext i
  fin_cases j <;> fin_cases i <;> norm_num [liftTangent,directions,Pi.single_apply]

variable {n : ℕ} {N : ReactionNetwork (Fin 12) (Fin 14) (Fin n)}

def coordinates (h : ∀ x c : State, x-c ∈ N.stoichSubspace ↔ totals x = totals c) :
    N.stoichSubspace ≃ₗ[ℝ] (Nine → ℝ) where
  toFun x := restrictTangent x.val
  invFun v := ⟨liftTangent v, by
    have eq : totals (liftTangent v) = totals 0 := by
      norm_num [liftTangent,totals]
      exact ⟨by ring,by ring,by ring⟩
    simpa using (h _ _).mpr eq⟩
  left_inv x := by
    have eq := (h x.val 0).mp (by simp)
    norm_num [totals] at eq
    apply Subtype.ext
    funext i
    fin_cases i <;> norm_num [liftTangent,restrictTangent,Fin.ofNat] <;> linarith
  right_inv v := by funext i; fin_cases i <;> rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem stoich_rank : Module.finrank ℝ erkFullNet.stoichSubspace = 9 ∧
    Module.finrank ℝ erkKonZeroNet.stoichSubspace = 9 := by
  constructor
  · simpa [Nine] using (coordinates classFull).finrank_eq
  · simpa [Nine] using (coordinates classKonZero).finrank_eq

theorem reduced_fderiv (k : Rates (Fin n)) (x : State) (i j : Nine) :
    reducedJacMat N k x i j =
      restrictTangent (fderiv ℝ (N.massActionVF k) x (liftTangent (Pi.single j 1))) i := by
  rw [lift_single]
  have a : HasDerivAt (fun t : ℝ => x + t • directions j) (directions j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (directions j)).const_add x)
  have b := (differentiable_field N k x).hasFDerivAt.comp_hasDerivAt_of_eq 0 a
    (by simp : x = x + (0 : ℝ) • directions j)
  exact (hasDerivAt_pi.mp b (Fin.ofNat 12 (i.val+3))).deriv

end CatalysisHopfERK.ERK
