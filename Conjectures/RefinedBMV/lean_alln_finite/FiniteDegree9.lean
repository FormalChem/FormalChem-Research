import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_9 : factorCheck 9 = true := by decide +kernel
theorem square_9 : (square 9).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
