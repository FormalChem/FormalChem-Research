import AffineRow221
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check221_27 : directCheck row221 27 (2^1600) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
