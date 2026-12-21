import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_24
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre24_l1 : (Stage8Universal.D512.Basis.pre24).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre56_l1 : (Stage8Universal.D512.Basis.pre56).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre88_l1 : (Stage8Universal.D512.Basis.pre88).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre120_l1 : (Stage8Universal.D512.Basis.pre120).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre152_l1 : (Stage8Universal.D512.Basis.pre152).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre184_l1 : (Stage8Universal.D512.Basis.pre184).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
