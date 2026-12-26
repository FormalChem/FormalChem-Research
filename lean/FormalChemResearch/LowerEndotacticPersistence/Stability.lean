module

public import FormalChemResearch.LowerEndotacticPersistence.Examples
public import Chemlib.Dynamics.LinearSystems
public import FormalChem.Foundations.Gershgorin

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Matrix Polynomial Chemlib.Dynamics Chemlib.Dynamics.LinearSystems
open FormalChem.Foundations.Gershgorin LowerEndotacticPersistence.Affine

def J : Matrix (Fin 3) (Fin 3) ℝ := !![-2,0,1;1,-2,0;0,1,-1]

theorem blowup3D_linearization :
    HasFDerivAt field3D J.toLin'.toContinuousLinearMap 1 := by
  have d (i : Fin 3) := hasFDerivAt_apply (𝕜 := ℝ) i (1 : Vec 3)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · apply ((d 2).sub ((d 0).pow 2)).congr_fderiv
    ext x
    norm_num [J,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  · apply ((d 0).sub ((d 1).pow 2)).congr_fderiv
    ext x
    norm_num [J,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  · apply (((d 1).sub (((d 2).pow 2).const_mul 2)).add ((d 2).pow 3)).congr_fderiv
    ext x
    norm_num [J,mulVec,dotProduct,Fin.sum_univ_succ]
    ring

theorem blowup3D_characteristic :
    J.trace = -5 ∧ J.det = -3 ∧ J.charpoly = X^3 + 5*X^2 + 8*X + 3 := by
  norm_num [J,Matrix.trace,Fin.sum_univ_succ,Matrix.charpoly,Matrix.det_fin_three,
    Matrix.charmatrix_apply,Matrix.diagonal_apply]
  rw [show (C (2:ℝ) : ℝ[X]) = 2 by simp [← one_add_one_eq_two]]
  ring

theorem blowup3D_hurwitz {z : ℂ} (hz : (complexify J).charpoly.IsRoot z) : z.re < 0 := by
  have le := root_re_nonpos (A := complexify J) (by
    intro i
    rw [rowRadius, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    fin_cases i <;> norm_num [complexify,J,Fin.sum_univ_succ]) hz
  apply lt_of_le_of_ne le
  intro he
  change (J.map Complex.ofRealHom).charpoly.IsRoot z at hz
  rw [Matrix.charpoly_map,
    blowup3D_characteristic.2.2,Polynomial.IsRoot] at hz
  norm_num at hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp [pow_succ,Complex.mul_re,Complex.mul_im,he] at hr hi
  nlinarith [congrArg (fun a : ℝ => a*z.im) hr]

theorem blowup3D_linear_stable :
    LocallyAsymptoticallyStableWithin Set.univ J.mulVec 0 := by
  rw [asymptoticallyStable_iff_spectrum]
  intro z hz
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_toLin'] at hz
  exact blowup3D_hurwitz hz

end LowerEndotacticPersistence
