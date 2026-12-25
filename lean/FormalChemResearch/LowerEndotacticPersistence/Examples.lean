module

public import FormalChemResearch.LowerEndotacticPersistence.Classical

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Chemlib.Kinetics Chemlib.Dynamics LowerEndotacticPersistence.Affine

def escape2D : ReactionNetwork (Fin 2) (Fin 4) (Fin 3) where
  complexVec := ![![0,0],![1,0],![0,1],![1,1]]
  source := ![0,0,3]
  target := ![1,2,2]

theorem escape2D_massAction (x : Vec 2) :
    escape2D.massActionVF 1 x = ![1-x 0*x 1,1] := by
  ext i
  fin_cases i <;> norm_num [ReactionNetwork.massActionVF_apply,ReactionNetwork.rxnVec,
    monomial,Fin.prod_univ_succ,Fin.sum_univ_succ,escape2D]; ring

theorem escape2D_isLowerEndotactic : (ofNatNetwork escape2D).IsLowerEndotactic := by
  apply (Network.isLowerEndotactic_iff_witness _).mpr
  intro r hr e he
  have a := hr 0
  have b := hr 1
  simp only [Pi.zero_apply] at a b
  fin_cases e <;> norm_num [ofNatNetwork,Network.change,escape2D,dotProduct,
    Fin.sum_univ_succ,Fin.exists_fin_succ] at he ⊢ <;> grind

def blowup3D : ReactionNetwork (Fin 3) (Fin 12) (Fin 7) where
  complexVec := ![![0,0,0],![1,0,0],![0,1,0],![0,0,1],![1,1,0],![0,1,1],
    ![1,0,1],![2,0,0],![0,2,0],![0,0,2],![0,0,3],![0,0,4]]
  source := ![1,2,3,7,8,9,10]
  target := ![4,5,6,0,2,3,11]

def rates3 : Rates (Fin 7) := ![1,1,1,1/2,1,2,1]

theorem rates3_pos : PosRates rates3 := by intro i; fin_cases i <;> norm_num [rates3]

def field3D (x : Vec 3) : Vec 3 :=
  ![x 2 - (x 0)^2, x 0 - (x 1)^2, x 1 - 2*(x 2)^2 + (x 2)^3]

theorem blowup3D_massAction : blowup3D.massActionVF rates3 = field3D := by
  ext x i
  fin_cases i <;> norm_num [ReactionNetwork.massActionVF_apply,ReactionNetwork.rxnVec,
    monomial,Fin.prod_univ_succ,Fin.sum_univ_succ,blowup3D,rates3,field3D] <;> ring

theorem blowup3D_isLowerEndotactic : (ofNatNetwork blowup3D).IsLowerEndotactic := by
  apply (Network.isLowerEndotactic_iff_witness _).mpr
  intro r hr e he
  have a := hr 0
  have b := hr 1
  have c := hr 2
  simp only [Pi.zero_apply] at a b c
  suffices ∃ j : Fin 3, 0 < r ⬝ᵥ (ofNatNetwork blowup3D).change (Fin.castAdd 4 j) ∧
      r ⬝ᵥ (ofNatNetwork blowup3D).src (Fin.castAdd 4 j) < r ⬝ᵥ (ofNatNetwork blowup3D).src e by
    obtain ⟨j,hj⟩ := this
    exact ⟨(Fin.castAdd 4 j),hj⟩
  fin_cases e <;> norm_num [ofNatNetwork,Network.change,blowup3D,dotProduct,
    Fin.sum_univ_succ,Fin.exists_fin_succ,Fin.castAdd] at he ⊢ <;> grind

theorem blowup3D_not_ordinaryEndotactic : ¬ (ofNatNetwork blowup3D).IsOrdinaryEndotactic := by
  intro h
  have hw := (Network.isDirEndotactic_iff_witness _ _).mp (h ![0,0,-1]) 6
  norm_num [ofNatNetwork,Network.change,blowup3D,dotProduct,
    Fin.sum_univ_succ,Fin.exists_fin_succ] at hw

theorem blowup3D_not_weaklyReversible : ¬ blowup3D.IsWeaklyReversible := by
  intro h
  rcases (h 3).cases_head with he | ⟨_,⟨e,he,_⟩,_⟩
  · norm_num [blowup3D] at he
  fin_cases e <;> norm_num [blowup3D] at he

theorem blowup3D_not_balanced (x : Vec 3) : ¬ blowup3D.IsComplexBalanced rates3 x :=
  fun h => blowup3D_not_weaklyReversible (blowup3D.weaklyReversible_of_balance rates3_pos h)

theorem blowup3D_equilibrium : field3D 1 = 0 := by
  ext i
  fin_cases i <;> norm_num [field3D]

theorem blowup3D_has_bounded_solution_and_persistent :
    IsGlobalForwardSolution field3D 1 (fun _ => 1) ∧
    ∀ (x : ℝ → Vec 3) (M : ℝ), IsGlobalForwardSolution field3D (x 0) x → IsPos (x 0) →
      (∀ t ≥ 0, ∀ i, x t i ≤ M) → ∃ ε : ℝ, 0 < ε ∧ ∀ t ≥ 0, ∀ i, ε ≤ x t i := by
  constructor
  · exact ⟨⟨rfl,fun t _ => by rw [blowup3D_equilibrium]; exact (hasDerivAt_const t _).hasDerivWithinAt⟩,
      fun t _ => by rw [blowup3D_equilibrium]; exact hasDerivAt_const t _⟩
  intro x M hx hp hu
  rw [← blowup3D_massAction] at hx
  exact bounded_persistent_of_lowerEndotactic blowup3D_isLowerEndotactic rates3_pos hp hx hu

end LowerEndotacticPersistence
