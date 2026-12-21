import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_10
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre10_l1 : (Stage8Universal.D512.Basis.pre10).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre42_l1 : (Stage8Universal.D512.Basis.pre42).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre74_l1 : (Stage8Universal.D512.Basis.pre74).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre106_l1 : (Stage8Universal.D512.Basis.pre106).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre138_l1 : (Stage8Universal.D512.Basis.pre138).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre170_l1 : (Stage8Universal.D512.Basis.pre170).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
