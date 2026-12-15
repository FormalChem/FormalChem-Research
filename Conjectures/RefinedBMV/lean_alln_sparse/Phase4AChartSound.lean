import BivariateExpPoly
import Phase4AChartBase

namespace RefinedBMV.AllNCubic.Interior
open Finset
noncomputable section

namespace Phase4AAtom

private def evalCoeffs (x : ℝ) : List Int → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + x * evalCoeffs x cs

private theorem eval_add (x : ℝ) (a b : List Int) :
    evalCoeffs x (addCoeffs a b) = evalCoeffs x a + evalCoeffs x b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,evalCoeffs]
  | cons c cs ih =>
    cases b with
    | nil => simp [addCoeffs,evalCoeffs]
    | cons d ds => simp [addCoeffs,evalCoeffs,ih] <;> ring

private theorem eval_neg (x : ℝ) (cs : List Int) :
    evalCoeffs x (cs.map (-·)) = -evalCoeffs x cs := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons c cs ih => simp [evalCoeffs,ih] <;> ring

private theorem eval_oneSubPow (x : ℝ) (c : Int) (h : Nat) :
    evalCoeffs x (oneSubPow c h) = (c : ℝ)*(1-x)^h := by
  induction h with
  | zero => simp [oneSubPow,evalCoeffs]
  | succ h ih =>
    rw [oneSubPow,eval_add,evalCoeffs,eval_neg,ih,pow_succ]
    push_cast
    ring

private theorem eval_prefixed (x : ℝ) (v : Nat) (cs : List Int) :
    evalCoeffs x (List.replicate v (0 : Int) ++ cs) = x^v * evalCoeffs x cs := by
  induction v with
  | zero => simp
  | succ v ih => simp [List.replicate_succ,evalCoeffs,ih,pow_succ] <;> ring

private theorem eval_polys (x : ℝ) (as : List Phase4AAtom) :
    evalCoeffs x (polys as) = (as.map fun a => (a.c:ℝ)*x^a.v*(1-x)^a.h).sum := by
  induction as with
  | nil => change evalCoeffs x (List.replicate 7 0 ++ []) = _; rw [eval_prefixed]; simp [evalCoeffs]
  | cons a as ih => simp [polys,eval_add,poly,eval_prefixed,eval_oneSubPow,ih] <;> ring

theorem checked_eval (g : Phase4AGroup) (h : g.check = true) (x : ℝ) :
    (g.raw.map fun a => (a.c:ℝ)*x^a.v*(1-x)^a.h).sum =
    (g.chart.map fun a => (a.c:ℝ)*x^a.v*(1-x)^a.h).sum := by
  rw [← eval_polys, ← eval_polys]
  exact congrArg _ (eq_of_beq h)

end Phase4AAtom

def Phase4AGroup.term (g : Phase4AGroup) (a : Phase4AAtom) : Term :=
  ⟨⟨-(g.m : Int),g.u,g.y⟩,⟨0,a.v,g.z+a.h⟩, fun e => (a.c:ℝ)*e^(g.eps+a.h)⟩

private def Phase4AGroup.factor (g : Phase4AGroup) (e β q : ℝ) :=
  e^g.eps * gapL e β^g.y * gapL e q^g.z * Real.exp ((-(g.m:ℝ)/3-e*g.u)*β)

private theorem Phase4AGroup.value_eq (g : Phase4AGroup) (a : Phase4AAtom)
    (e β q : ℝ) (he : 0 < e) :
    (g.term a).value e β q =
      g.factor e β q * ((a.c:ℝ)*Real.exp (-e*q)^a.v*(1-Real.exp (-e*q))^a.h) := by
  have hgap : 1-Real.exp (-e*q) = e*gapL e q := by
    unfold gapL
    field_simp [he.ne']
  have ht : (0 / 3 - e * (a.v:ℝ))*q = (a.v:ℝ)*(-e*q) := by ring
  simp only [Term.value,term,factor,Int.cast_neg,Int.cast_natCast,Int.cast_zero,pow_add]
  rw [Real.exp_add,ht,Real.exp_nat_mul,hgap,mul_pow]
  ring

theorem Phase4AGroup.checked_value (g : Phase4AGroup) (h : g.check = true)
    (e β q : ℝ) (he : 0 < e) :
    (g.raw.map fun a => (g.term a).value e β q).sum =
    (g.chart.map fun a => (g.term a).value e β q).sum := by
  have factor (as : List Phase4AAtom) :
      (as.map fun a => (g.term a).value e β q).sum =
      g.factor e β q * (as.map fun a => (a.c:ℝ)*Real.exp (-e*q)^a.v*(1-Real.exp (-e*q))^a.h).sum := by
    induction as with
    | nil => simp
    | cons a as ih => simp only [List.map_cons,List.sum_cons,ih,mul_add,g.value_eq a e β q he]
  rw [factor,factor,Phase4AAtom.checked_eval g h]

end
end RefinedBMV.AllNCubic.Interior
