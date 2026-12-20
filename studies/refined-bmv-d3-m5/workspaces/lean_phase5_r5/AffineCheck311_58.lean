import AffineRow311
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check311_58 : directCheck row311 58 (2^1664) 128 9 = true := by decide +kernel
theorem check311_59 : directCheck row311 59 (2^1664) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
