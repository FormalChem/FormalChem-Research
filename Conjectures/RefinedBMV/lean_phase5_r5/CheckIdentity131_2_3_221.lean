import Rebase131_2_3_221
import Recipes
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

theorem compare131_2_3_221 :
    let p := formal formula131_2_3_221
    (axesOK row131_2_3_221 && valid p.degrees && Nat.ble (sourceBound row131_2_3_221 + p.sizeBound + 1) B &&
      decide (Dense.resumed row131_2_3_221 85 prefix131_2_3_221 = p.signed.read)) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
