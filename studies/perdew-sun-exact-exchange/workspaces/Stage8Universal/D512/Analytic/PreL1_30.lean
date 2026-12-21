import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_30
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre30_l1 : (Stage8Universal.D512.Basis.pre30).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre62_l1 : (Stage8Universal.D512.Basis.pre62).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre94_l1 : (Stage8Universal.D512.Basis.pre94).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre126_l1 : (Stage8Universal.D512.Basis.pre126).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre158_l1 : (Stage8Universal.D512.Basis.pre158).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre190_l1 : (Stage8Universal.D512.Basis.pre190).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
