import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_32 : directCheck row311 32 (2^1408) 128 9 = true := by decide +kernel
theorem check311_33 : directCheck row311 33 (2^1408) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
