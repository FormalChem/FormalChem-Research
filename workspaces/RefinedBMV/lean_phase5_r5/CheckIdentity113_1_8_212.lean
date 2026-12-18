import Rebase113_1_8_212
import Recipes
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

theorem compare113_1_8_212 :
    let p := formal formula113_1_8_212
    (axesOK row113_1_8_212 && valid p.degrees && Nat.ble (sourceBound row113_1_8_212 + p.sizeBound + 1) B &&
      decide (Dense.resumed row113_1_8_212 55 prefix113_1_8_212 = p.signed.read)) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
