import AffineRow131_2_3_221
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check131_2_3_221_52 : directCheck row131_2_3_221 52 (2^2048) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
