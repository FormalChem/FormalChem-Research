import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_0 : directCheck row311 0 (2^1152) 128 9 = true := by decide +kernel
theorem check311_1 : directCheck row311 1 (2^1152) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
