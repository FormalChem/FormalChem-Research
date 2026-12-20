import AffineRow113_1_8_212
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check113_1_8_212_147 : directCheck row113_1_8_212 147 (2^2304) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
