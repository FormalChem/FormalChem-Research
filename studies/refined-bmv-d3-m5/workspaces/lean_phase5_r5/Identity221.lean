import AffineRow221
import Recipes
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
namespace RefinedBMV.Phase5R5.Kronecker

theorem identity221 : identityOK row221 (formal formula221) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
