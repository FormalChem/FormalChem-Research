import Newton
import Polynomials
import Mathlib.Algebra.MonoidAlgebra.Basic

namespace RefinedBMV.Phase7H.Newton
open Real
noncomputable section
set_option maxHeartbeats 1000000

abbrev Plane := AddMonoidAlgebra ℝ (ℝ × ℝ)

def character (t u : ℝ) : Multiplicative (ℝ × ℝ) →* ℝ where
  toFun p := exp (p.toAdd.1*t) * exp (p.toAdd.2*u)
  map_one' := by simp
  map_mul' := by
    intro x y
    change exp ((x.toAdd.1+y.toAdd.1)*t) * exp ((x.toAdd.2+y.toAdd.2)*u) = _
    simp only [add_mul, exp_add]
    ring

def eval (t u : ℝ) : Plane →+* ℝ :=
  (AddMonoidAlgebra.lift ℝ ℝ (ℝ × ℝ) (character t u)).toRingHom

def atomList (p : Plane) : List Atom :=
  p.coeff.support.toList.map (fun a => ⟨a.1,a.2,p.coeff a⟩)

theorem eval_series (t u : ℝ) (p : Plane) : eval t u p = series (atomList p) t u := by
  classical
  change AddMonoidAlgebra.lift ℝ ℝ _ (character t u) p = _
  rw [AddMonoidAlgebra.lift_apply, series, atomList, List.map_map,
    ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  simp only [Finsupp.sum, character, smul_eq_mul, MonoidHom.coe_mk, OneHom.coe_mk,
    Function.comp_apply, mul_assoc]
  rfl

def expo (a b : ℝ) : Plane := AddMonoidAlgebra.single (a,b) 1

theorem eval_expo (t u a b : ℝ) : eval t u (expo a b) = exp (a*t)*exp (b*u) := by
  change AddMonoidAlgebra.lift ℝ ℝ _ (character t u) _ = _
  rw [expo, AddMonoidAlgebra.lift_single, one_smul]
  rfl

def scalar (x : ℝ) : Plane := algebraMap ℝ Plane x

theorem eval_scalar (t u a : ℝ) : eval t u (scalar a) = a := by
  exact (AddMonoidAlgebra.lift ℝ ℝ (ℝ × ℝ) (character t u)).commutes a

def input (n : ℝ) : Point Plane :=
  ⟨scalar n, expo 5 0, expo 0 5, expo n 0, expo 0 n⟩

end
end RefinedBMV.Phase7H.Newton
