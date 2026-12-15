import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_16 : directCheck row311 16 (2^1280) 128 9 = true := by decide +kernel
theorem check311_17 : directCheck row311 17 (2^1280) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
