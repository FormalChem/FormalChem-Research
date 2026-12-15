import Phase4AFactorSound
import Phase4ATerms
import Phase4AReceiptBase

namespace RefinedBMV.AllNCubic.Interior
noncomputable section
open Phase4ASource

/-- The low 35 bits of each term select its monomial in the two cube-root
exponentials, the two geometric steps, the two gaps, and epsilon. -/
def phase4aWordValue (w : Nat) (X Y U V b q e : ℝ) : ℝ :=
  let magnitude := w >>> 36
  let c : Int := if (w >>> 35) % 2 = 0 then magnitude else -(magnitude:Int)
  (c:ℝ)*e^phase4aWordDigit w 6*q^phase4aWordDigit w 5*b^phase4aWordDigit w 4*
    V^phase4aWordDigit w 3*U^phase4aWordDigit w 2*Y^phase4aWordDigit w 1*X^phase4aWordDigit w 0

theorem phase4a_value_of_word (w : Nat) (e β q : ℝ) :
    (phase4aDecode w).value e β q = atChart (phase4aWordValue w) e β q := by
  have axis (m t : Nat) (x : ℝ) :
      Real.exp ((-(m:ℝ)/3-e*t)*x) = root x^m*step e x^t := by
    rw [root,step,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    congr 1; push_cast; ring
  simp only [Term.value,phase4aDecode,phase4aWordValue,phase4aWordDigit,atChart,
    Int.cast_neg,Int.cast_natCast,Real.exp_add,axis]
  ring

end
end RefinedBMV.AllNCubic.Interior
