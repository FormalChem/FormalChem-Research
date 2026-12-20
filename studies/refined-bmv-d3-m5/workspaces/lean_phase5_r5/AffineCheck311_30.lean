import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_30 : directCheck row311 30 (2^1408) 128 9 = true := by decide +kernel
theorem check311_31 : directCheck row311 31 (2^1408) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
