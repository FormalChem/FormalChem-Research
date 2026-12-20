import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_24 : directCheck row311 24 (2^1344) 128 9 = true := by decide +kernel
theorem check311_25 : directCheck row311 25 (2^1344) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
