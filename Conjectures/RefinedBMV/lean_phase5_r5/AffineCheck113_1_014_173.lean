import AffineRow113_1_014
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check113_1_014_173 : directCheck row113_1_014 173 (2^2048) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
