import Rebase122_3_2_032
import Recipes
set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000
namespace RefinedBMV.Phase5R5.Kronecker

theorem compare122_3_2_032 :
    let p := formal formula122_3_2_032
    (axesOK row122_3_2_032 && valid p.degrees && Nat.ble (sourceBound row122_3_2_032 + p.sizeBound + 1) B &&
      decide (Dense.resumed row122_3_2_032 92 prefix122_3_2_032 = p.signed.read)) = true := by decide +kernel

end RefinedBMV.Phase5R5.Kronecker
