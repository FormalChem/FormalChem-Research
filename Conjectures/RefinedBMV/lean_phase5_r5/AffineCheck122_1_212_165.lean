import AffineRow122_1_212
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check122_1_212_165 : directCheck row122_1_212 165 (2^2752) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
