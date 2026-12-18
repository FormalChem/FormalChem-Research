import BandedArithmetic

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_19 : factorCheck 19 = true := by decide +kernel
theorem square_valid_19 : (square 19).valid = true := by decide +kernel
theorem lower_band_19 : bandCheck 19 false = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
