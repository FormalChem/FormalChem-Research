import AffineRow131_2_3_221
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check131_2_3_221_141 : directCheck row131_2_3_221 141 (2^2752) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
