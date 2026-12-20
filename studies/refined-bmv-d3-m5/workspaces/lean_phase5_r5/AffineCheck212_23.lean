import AffineRow212
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check212_23 : directCheck row212 23 (2^1216) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
