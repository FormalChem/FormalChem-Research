import AffineRow131_6_041
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check131_6_041_172 : directCheck row131_6_041 172 (2^2752) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
