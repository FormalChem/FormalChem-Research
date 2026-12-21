import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_26
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre26_l1 : (Stage8Universal.D512.Basis.pre26).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre58_l1 : (Stage8Universal.D512.Basis.pre58).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre90_l1 : (Stage8Universal.D512.Basis.pre90).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre122_l1 : (Stage8Universal.D512.Basis.pre122).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre154_l1 : (Stage8Universal.D512.Basis.pre154).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre186_l1 : (Stage8Universal.D512.Basis.pre186).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
