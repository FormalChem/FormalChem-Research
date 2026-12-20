import Rebase122_1_212
import Recipes
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

theorem compare122_1_212 :
    let p := formal formula122_1_212
    (axesOK row122_1_212 && valid p.degrees && Nat.ble (sourceBound row122_1_212 + p.sizeBound + 1) B &&
      decide (Dense.resumed row122_1_212 110 prefix122_1_212 = p.signed.read)) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
