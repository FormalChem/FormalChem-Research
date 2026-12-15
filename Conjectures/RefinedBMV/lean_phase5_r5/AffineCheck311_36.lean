import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_36 : directCheck row311 36 (2^1472) 128 9 = true := by decide +kernel
theorem check311_37 : directCheck row311 37 (2^1472) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
