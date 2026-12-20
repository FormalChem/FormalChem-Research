import BandedArithmetic

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_20 : factorCheck 20 = true := by decide +kernel
theorem square_valid_20 : (square 20).valid = true := by decide +kernel
theorem lower_band_20 : bandCheck 20 false = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
