import AffineRow212
import Recipes
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 200000000
namespace RefinedBMV.Phase5R5.Kronecker

theorem identity212 : identityOK row212 (formal formula212) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
