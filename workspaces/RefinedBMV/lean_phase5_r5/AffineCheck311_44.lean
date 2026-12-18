import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_44 : directCheck row311 44 (2^1536) 128 9 = true := by decide +kernel
theorem check311_45 : directCheck row311 45 (2^1536) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
