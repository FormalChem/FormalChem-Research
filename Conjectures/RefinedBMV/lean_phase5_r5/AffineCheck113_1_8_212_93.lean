import AffineRow113_1_8_212
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check113_1_8_212_93 : directCheck row113_1_8_212 93 (2^1856) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
