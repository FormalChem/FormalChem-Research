import AffineRow221
set_option maxRecDepth 60000
set_option Elab.async false
set_option maxHeartbeats 100000000
namespace RefinedBMV.Phase5R5

theorem check221_60 : directCheck row221 60 (2^1856) 128 9 = true := by decide +kernel

end RefinedBMV.Phase5R5
