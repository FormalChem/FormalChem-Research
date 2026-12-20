import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_39 : factorCheck 39 = true := by decide +kernel
theorem square_39 : (square 39).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
