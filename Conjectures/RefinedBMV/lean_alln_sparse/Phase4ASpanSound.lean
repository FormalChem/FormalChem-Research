import Phase4APackedSound
import Phase4ARunSound

namespace RefinedBMV.AllNCubic.Interior.Phase4AKronecker
open MvPolynomial
noncomputable section

def inner (w : Nat) : Poly :=
  let d := phase4aWordDigit w
  C (phase4aWordCoefficient w) * X 0^(d 6) * X 1^(d 5) * X 2^(d 4) *
    X 3^(d 3) * X 4^(d 2)

def span (s n : Nat) : Poly :=
  ((List.range' s n).map fun i => inner (phase4aOrigWord i)).sum

def packingBase : ℤ := 2^44
def pack : Poly →+* ℤ := eval (fun i => packingBase^(stride i))

theorem pack_inner (w : Nat) :
    pack (inner w) = phase4aWordCoefficient w * packingBase^(phase4aPosition w) := by
  simp only [pack,inner,map_mul,map_pow,eval_C,eval_X,phase4aPosition]
  simp [stride,← pow_mul,mul_assoc,← pow_add]
  left
  apply congrArg (fun n : Nat => packingBase^n)
  norm_num <;> ring

theorem pack_span (s n : Nat) : pack (span s n) = (phase4aRun s n).packed := by
  rw [span,map_list_sum,phase4a_run_as_sum]
  simp only [List.map_map,Function.comp_def,pack_inner,packingBase]

theorem span_of_checked_integer {s n : Nat} (p : Poly)
    (degrees : ∀ i, (p-span s n).degreeOf i < widths i)
    (bound : ∀ k ∈ (p-span s n).support, |(p-span s n).coeff k| < packingBase)
    (checked : pack p = (phase4aRun s n).packed) : p = span s n := by
  apply sub_eq_zero.mp
  apply eval_injective_on_box _ packingBase (by decide +kernel) degrees bound
  change pack (p-span s n) = 0
  rw [map_sub,pack_span,checked,sub_self]

end
end RefinedBMV.AllNCubic.Interior.Phase4AKronecker
