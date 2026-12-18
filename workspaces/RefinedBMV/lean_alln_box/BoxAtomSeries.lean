import BoxAxisPoly
import BoxSparseFactors

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

def BoxAtom.powerPoly (a : BoxAtom) (k l : ℕ) : Polynomial ℚ :=
  C (a.weight:ℚ)*(X*C (1/22:ℚ))^a.epsDegree *
    boxAxisPoly (a.betaThirds/3) k a.betaDegree a.betaStep *
    boxAxisPoly (a.qThirds/3) l a.qDegree a.qStep

/-- Cauchy product in ε for the two separated axes of a source monomial. -/
def BoxAtom.entry (a : BoxAtom) (k l j : ℕ) : ℚ :=
  (a.weight:ℚ)*(1/22:ℚ)^a.epsDegree *
    (if a.epsDegree ≤ j then
      ∑ i ∈ Finset.range (j-a.epsDegree+1),
        boxAxisEntry (a.betaThirds/3) k a.betaDegree a.betaStep i *
          boxAxisEntry (a.qThirds/3) l a.qDegree a.qStep (j-a.epsDegree-i)
    else 0)

theorem box_atom_poly_coeff (a : BoxAtom) (k l j : ℕ) :
    (a.powerPoly k l).coeff j = a.entry k l j := by
  let p := boxAxisPoly (a.betaThirds/3) k a.betaDegree a.betaStep
  let q := boxAxisPoly (a.qThirds/3) l a.qDegree a.qStep
  have h : a.powerPoly k l =
      C ((a.weight:ℚ)*(1/22:ℚ)^a.epsDegree)*((p*q)*X^a.epsDegree) := by
    dsimp [p,q,BoxAtom.powerPoly]
    rw [map_mul,map_pow,mul_pow]
    ring
  rw [h,coeff_C_mul,coeff_mul_X_pow',BoxAtom.entry]
  by_cases he : a.epsDegree ≤ j
  · simp only [he,ite_true,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      p,q,box_axis_poly_coeff]
  · simp [he]

theorem box_atom_series (a : BoxAtom) {e : ℝ} (he : 0 < e) :
    Represents (fun k l => evalRat (a.powerPoly k l) (22*e))
      (fun β q => boxTermsValue e β q [a.toTerm]) := by
  let ca : ℝ := (a.betaThirds:ℝ)/3
  let cb : ℝ := (a.qThirds:ℝ)/3
  let w : ℝ := a.weight*e^a.epsDegree
  let A (k : ℕ) := gapMoment k a.betaDegree ca e a.betaStep / k.factorial
  let B (l : ℕ) := gapMoment l a.qDegree cb e a.qStep / l.factorial
  have eval (k l : ℕ) : evalRat (a.powerPoly k l) (22*e) = w*A k*B l := by
    have h₁ := box_axis_poly_eval ((a.betaThirds:ℚ)/3) k a.betaDegree a.betaStep e
    have h₂ := box_axis_poly_eval ((a.qThirds:ℚ)/3) l a.qDegree a.qStep e
    simp [evalRat] at h₁ h₂
    simp [BoxAtom.powerPoly,evalRat,w,A,B,ca,cb,h₁,h₂]
  intro β q
  let fb := Real.exp ((ca-e*a.betaStep)*β)*gapL e β^a.betaDegree
  let fq := Real.exp ((cb-e*a.qStep)*q)*gapL e q^a.qDegree
  have hβ : HasSum (fun k => A k*β^k) fb := axis_series _ _ _ _ he
  have hq : HasSum (fun l => B l*q^l) fq := axis_series _ _ _ _ he
  refine ⟨fun i => w*A i*fq, fun i => ?_, ?_⟩
  · simpa [eval,mul_assoc] using hq.mul_left (w*A i)
  · have H := (hβ.mul_left w).mul_right fq
    convert H using 1
    · funext k; ring
    · change (a.toTerm.2:ℝ)*a.toTerm.1.value e β q + 0 = w*fb*fq
      simp [BoxAtom.toTerm,BoxMonomial.value,w,fb,fq,ca,cb,Real.exp_add]
      ring_nf

def boxAtomsPoly (s : List BoxAtom) (k l : ℕ) : Polynomial ℚ :=
  (s.map (fun a => a.powerPoly k l)).sum

theorem box_atoms_series (s : List BoxAtom) {e : ℝ} (he : 0 < e) :
    Represents (fun k l => evalRat (boxAtomsPoly s k l) (22*e))
      (fun β q => boxTermsValue e β q (s.map BoxAtom.toTerm)) := by
  induction s with
  | nil =>
    intro β q; refine ⟨fun _ => 0,?_,?_⟩ <;> simp [boxAtomsPoly,boxTermsValue,evalRat]
  | cons a t ih =>
    have h := represents_add (box_atom_series a he) ih
    simpa [boxAtomsPoly,evalRat,boxTermsValue] using h

theorem box_atoms_poly_eq (a : BoxExpr) (s : List BoxAtom) (hs : boxExprTerms a = s.map BoxAtom.toTerm)
    (k l : ℕ) (e : ℝ) (he : 0 < e) :
    evalRat (boxAtomsPoly s k l) (22*e) = evalRat (a.poly k l) (22*e) := by
  have h := box_represents_unique (box_atoms_series s he) (a.poly_represents he)
    (fun β q _ _ => hs ▸ box_expr_terms_value a e β q)
  exact congrFun (congrFun h k) l

end
end RefinedBMV.AllNCubic.Interior
