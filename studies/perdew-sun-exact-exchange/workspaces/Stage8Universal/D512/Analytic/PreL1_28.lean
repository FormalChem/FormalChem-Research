import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_28
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre28_l1 : (Stage8Universal.D512.Basis.pre28).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre60_l1 : (Stage8Universal.D512.Basis.pre60).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre92_l1 : (Stage8Universal.D512.Basis.pre92).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre124_l1 : (Stage8Universal.D512.Basis.pre124).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre156_l1 : (Stage8Universal.D512.Basis.pre156).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre188_l1 : (Stage8Universal.D512.Basis.pre188).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
