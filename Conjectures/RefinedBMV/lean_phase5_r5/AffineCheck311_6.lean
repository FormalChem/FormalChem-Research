import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_6 : directCheck row311 6 (2^1216) 128 9 = true := by decide +kernel
theorem check311_7 : directCheck row311 7 (2^1216) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
