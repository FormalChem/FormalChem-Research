import AffineRow131_6_041
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check131_6_041_119 : directCheck row131_6_041 119 (2^2368) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
