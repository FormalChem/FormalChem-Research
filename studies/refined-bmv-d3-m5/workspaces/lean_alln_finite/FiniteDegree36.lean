import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_36 : factorCheck 36 = true := by decide +kernel
theorem square_36 : (square 36).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
