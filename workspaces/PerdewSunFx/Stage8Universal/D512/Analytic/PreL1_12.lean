import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_12
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre12_l1 : (Stage8Universal.D512.Basis.pre12).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre44_l1 : (Stage8Universal.D512.Basis.pre44).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre76_l1 : (Stage8Universal.D512.Basis.pre76).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre108_l1 : (Stage8Universal.D512.Basis.pre108).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre140_l1 : (Stage8Universal.D512.Basis.pre140).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre172_l1 : (Stage8Universal.D512.Basis.pre172).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
