import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_50 : directCheck row311 50 (2^1600) 128 9 = true := by decide +kernel
theorem check311_51 : directCheck row311 51 (2^1600) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
