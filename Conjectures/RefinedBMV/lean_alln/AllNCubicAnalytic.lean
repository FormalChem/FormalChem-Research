import AllNCubicCore
import AllNCubicMoments
import MomentDominance
import RoundedBernstein
import OrderedGapBridge
import ExponentialPolynomial
import ZeroCenterReduction
import InteriorProfile

namespace RefinedBMV.AllNCubic

/-- Positivity of the two finite exponential-polynomial numerators on the positive
log charts implies the exact mixed-derivative condition required by ExtremeWalk. -/
theorem mixedDerivNonpos_of_uniform_squares (n : ℕ) (hn : 1 ≤ n)
    (boundary : ∀ w, 0 < w → 0 ≤ uniformBoundarySquare (n:ℝ)⁻¹ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))) w)
    (interior : ∀ β q, 0 < β → 0 < q → 0 ≤ uniformInteriorSquare (n:ℝ)⁻¹ (inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))) β q) :
    MixedDerivNonpos n := by
  exact mixedDeriv_of_branches n (zero_center_of_uniform_square n hn boundary)
    (fun _ hc => mixedAt_of_uniform_interior n hn hc interior)

end RefinedBMV.AllNCubic
