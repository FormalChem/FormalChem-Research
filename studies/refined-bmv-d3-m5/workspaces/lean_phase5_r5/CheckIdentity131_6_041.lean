import Rebase131_6_041
import Recipes
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

theorem compare131_6_041 :
    let p := formal formula131_6_041
    (axesOK row131_6_041 && valid p.degrees && Nat.ble (sourceBound row131_6_041 + p.sizeBound + 1) B &&
      decide (Dense.resumed row131_6_041 70 prefix131_6_041 = p.signed.read)) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
