import BoxFactors
import BoxSyntax

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

namespace BoxExpr

def value (e β q : ℝ) : BoxExpr → ℝ
  | .scalar c => c
  | .epsilon => e
  | .betaGap => gapL e β
  | .qGap => gapL e q
  | .expRate b s r t => Real.exp ((b+s*e)*β+(r+t*e)*q)
  | .add u v => value e β q u + value e β q v
  | .sub u v => value e β q u - value e β q v
  | .mul u v => value e β q u * value e β q v

private def eps : Polynomial ℚ := X*C (1/22:ℚ)

private def concentrated (p : Polynomial ℚ) (k l : ℕ) := if k=0 ∧ l=0 then p else 0

private def rate (c s : ℚ) : Polynomial ℚ := C c + C s*eps

/-- Exact polynomial coefficients, before the dyadic truncation, in x = 22 ε. -/
def poly : BoxExpr → ℕ → ℕ → Polynomial ℚ
  | .scalar c => concentrated (C c)
  | .epsilon => concentrated eps
  | .betaGap => betaGapFactor 22
  | .qGap => qGapFactor 22
  | .expRate b s q t => expFactor (rate b s) (rate q t)
  | .add u v => fun k l => u.poly k l + v.poly k l
  | .sub u v => fun k l => u.poly k l - v.poly k l
  | .mul u v => fun k l => ∑ i ∈ range (k+1), ∑ j ∈ range (l+1),
      u.poly i j * v.poly (k-i) (l-j)

private theorem concentrated_represents (p : Polynomial ℚ) (x : ℝ) :
    Represents (fun i j => evalRat (concentrated p i j) x) (fun _ _ => evalRat p x) := by
  intro β q
  refine ⟨fun i => if i=0 then evalRat p x else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i=0
    · subst i
      convert (hasSum_ite_eq (0:ℕ) (evalRat p x)) using 1 <;>
        first | rfl | (funext j; by_cases hj : j = 0 <;> simp [concentrated,evalRat,hj]) | simp
    · simp [concentrated,evalRat,hi]
  · simpa +contextual [ite_mul] using (hasSum_ite_eq (0:ℕ) (evalRat p x))

private theorem eps_eval (e : ℝ) : evalRat eps (22*e) = e := by
  simp [evalRat,eps]

theorem poly_represents (a : BoxExpr) {e : ℝ} (he : 0 < e) :
    Represents (fun i j => evalRat (a.poly i j) (22*e)) (fun β q => value e β q a) := by
  induction a with
  | scalar c =>
    simpa [poly,value,evalRat] using concentrated_represents (C c) (22*e)
  | epsilon => simpa [poly,value,eps_eval] using concentrated_represents eps (22*e)
  | betaGap => exact betaGapFactor_series 22 (by decide +kernel) he
  | qGap => exact qGapFactor_series 22 (by decide +kernel) he
  | expRate b s q t =>
    have hr (z w : ℚ) : evalRat (rate z w) (22*e) = (z:ℝ)+(w:ℝ)*e := by
      have h := eps_eval e
      simpa [rate,evalRat] using congrArg (fun y : ℝ => (z:ℝ)+(w:ℝ)*y) h
    simpa [poly,value,hr] using expFactor_series (rate b s) (rate q t) (22*e)
  | add a b ha hb => simpa [poly,value,evalRat] using represents_add ha hb
  | sub a b ha hb => simpa [poly,value,evalRat] using represents_sub ha hb
  | mul a b ha hb =>
    convert cauchy_represents ha hb using 1 <;> first | rfl | skip
    funext i j
    simp [poly,evalRat,cauchy]

end BoxExpr
end
end RefinedBMV.AllNCubic.Interior
