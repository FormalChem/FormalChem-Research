import ThroughFifty
import AxisBoundary

namespace RefinedBMV.Phase7H.Newton

/-- The short proof for the finite interval lets the integer applications
of the Newton expansion start at order 51. -/
theorem claims_of_tail (tail : ∀ M : ℝ, 0 ≤ M → Stage 51 (51+M) M) : QuinticClaims := by
  apply claims_of_strictRows
  intro n hn
  by_cases hf : n ≤ 50
  · exact strictRows_through_fifty n hn hf
  have he : (51:ℝ) ≤ n := by exact_mod_cast (show 51 ≤ n by omega)
  have hm := sub_nonneg.mpr he
  apply strictRows_of_cleared n hn
  have h := cleared_of_rows hm (rows_of_stage (by positivity : 0 < (51:ℝ) + (n - 51))
    (by decide : 1 ≤ 51) le_rfl (tail _ hm))
  rwa [show (51:ℝ) + (n - 51) = n by ring] at h

theorem claims_of_certified_tail (h : Code.Certified 51) : QuinticClaims :=
  claims_of_tail (Code.tail_of_certified h)

theorem claims_of_interior_tail (h : Code.Interior 51) : QuinticClaims :=
  claims_of_tail fun _ hM => Code.stage_of_interior (by decide) h hM

#print axioms claims_of_tail
#print axioms claims_of_certified_tail
#print axioms claims_of_interior_tail

end RefinedBMV.Phase7H.Newton
