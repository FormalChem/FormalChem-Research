import Conjectures.LowerEndotacticPersistence.Examples.BlowUp3D

namespace LowerEndotacticPersistence

open GAC.Persistence (massAction contDiff_one_massAction)
open Matrix
noncomputable section

def blowup3DJacobian : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2, 0, 1; 1, -2, 0; 0, 1, -1]

theorem blowup3D_linearization (v : Fin 3 → ℝ) :
    fderiv ℝ (massAction blowup3DNatNetwork blowup3DRates) ![1,1,1] v =
      blowup3DJacobian *ᵥ v := by
  let p : Fin 3 → ℝ := ![1,1,1]
  let g := fun t : ℝ => p + t • v
  have dg : HasDerivAt g v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have h := ((contDiff_one_massAction blowup3DNatNetwork blowup3DRates).differentiable
    one_ne_zero (g 0)).hasFDerivAt.comp_hasDerivAt 0 dg
  have h0 : g 0 = p := by simp [g]
  rw [h0] at h
  apply h.unique
  apply hasDerivAt_pi.mpr
  intro i
  have d := hasDerivAt_pi.mp dg
  simp only [Function.comp_apply, blowup3D_massAction]
  fin_cases i
  · convert (d 2).sub ((d 0).pow 2) using 1 <;> try rfl
    norm_num [g,p,blowup3DJacobian,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val]; ring
  · convert (d 0).sub ((d 1).pow 2) using 1 <;> try rfl
    norm_num [g,p,blowup3DJacobian,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val]; ring
  · convert ((d 1).sub (((d 2).pow 2).const_mul 2)).add ((d 2).pow 3) using 1 <;> try rfl
    norm_num [g,p,blowup3DJacobian,mulVec,dotProduct,Fin.sum_univ_succ,Matrix.cons_val]; ring

theorem blowup3D_characteristic (z : ℂ) :
    (blowup3DJacobian.map Complex.ofReal).charpoly.eval z = z^3 + 5*z^2 + 8*z + 3 := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  norm_num [Matrix.scalar_apply, Matrix.diagonal_apply, blowup3DJacobian, Matrix.cons_val]
  ring

theorem blowup3D_hurwitz {z : ℂ}
    (hz : Module.End.HasEigenvalue (blowup3DJacobian.map Complex.ofReal).toLin' z) : z.re < 0 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Polynomial.IsRoot.def, blowup3D_characteristic] at hz
  have h : (z+2)^2 * (z+1) = 1 := by linear_combination hz
  by_contra! hn
  have h2 : 2 ≤ ‖z+2‖ := le_trans (by simpa using hn : 2 ≤ (z+2).re) (Complex.re_le_norm _)
  have h1 : 1 ≤ ‖z+1‖ := le_trans (by simpa using hn : 1 ≤ (z+1).re) (Complex.re_le_norm _)
  have hh := congrArg norm h
  rw [norm_mul, norm_pow, norm_one] at hh
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z+2‖)]

end
end LowerEndotacticPersistence
