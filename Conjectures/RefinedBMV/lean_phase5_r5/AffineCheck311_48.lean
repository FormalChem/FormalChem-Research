import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_48 : directCheck row311 48 (2^1536) 128 9 = true := by decide +kernel
theorem check311_49 : directCheck row311 49 (2^1536) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
