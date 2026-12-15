import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace RefinedBMV.Probe5B
open Set
noncomputable section
def Chain : List ℝ → (ℝ → ℝ) → Prop
  | [], f => ∀ x, f x = 0
  | a :: rest, f => 0 ≤ f 0 ∧ ∃ g : ℝ → ℝ,
      (∀ x, HasDerivAt f (g x + a*f x) x) ∧ Chain rest g

theorem chain_nonneg {rates : List ℝ} {f : ℝ → ℝ} (h : Chain rates f)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  induction rates generalizing f x with
  | nil => exact le_of_eq (h x).symm
  | cons a rest ih =>
    obtain ⟨h0,g,hd,hg⟩ := h
    let F := fun u : ℝ => Real.exp (-a*u)*f u
    have hf (u : ℝ) : HasDerivAt F (Real.exp (-a*u)*g u) u := by
      apply ((((hasDerivAt_id' u).const_mul (-a)).exp).mul (hd u)).congr_deriv
      ring
    have hm : MonotoneOn F (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => Real.exp (-a*t)*g t)
        (convex_Ici _) (fun u _ => (hf u).continuousAt.continuousWithinAt)
        (fun u _ => (hf u).hasDerivWithinAt)
        (fun u hu => mul_nonneg (Real.exp_pos _).le (ih hg (interior_subset hu)))
    have hF := hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr hx) hx
    have he : 0 ≤ Real.exp (-a*x)*f x :=
      le_trans (by simpa [F] using h0 : 0 ≤ F 0) hF
    exact nonneg_of_mul_nonneg_right he (Real.exp_pos _)

/-- Handles the negative central coefficient after removing a common monomial. -/
theorem donor {A C E b u v x y : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hb : b ≤ 0) (hu : 0 ≤ b+u) (hv : 0 ≤ b+v)
    (hs : 0 ≤ A*x^2-x*y+C*y^2) (he : E = A*u*x^2 + b*x*y + C*v*y^2) :
    0 ≤ E := by
  rw [he, show A*u*x^2 + b*x*y + C*v*y^2 =
    A*(b+u)*x^2 + C*(b+v)*y^2 + (-b)*(A*x^2-x*y+C*y^2) by ring]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha hu) (sq_nonneg _))
    (mul_nonneg (mul_nonneg hc hv) (sq_nonneg _))) (mul_nonneg (neg_nonneg.mpr hb) hs)

theorem three_forms (x y : ℝ) :
    0 ≤ 1/2*x^2-x*y+1*y^2 ∧ 0 ≤ 15/16*x^2-x*y+2/3*y^2 ∧
    0 ≤ 3/2*x^2-x*y+1/6*y^2 := by
  refine ⟨?_,?_,?_⟩
  · nlinarith only [sq_nonneg (x-y), sq_nonneg y]
  · nlinarith only [sq_nonneg (15*x-8*y), sq_nonneg y]
  · nlinarith only [sq_nonneg (3*x-y)]
#print axioms chain_nonneg
#print axioms donor
#print axioms three_forms
end
end RefinedBMV.Probe5B
