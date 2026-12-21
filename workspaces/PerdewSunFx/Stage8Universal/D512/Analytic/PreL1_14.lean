import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_14
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre14_l1 : (Stage8Universal.D512.Basis.pre14).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre46_l1 : (Stage8Universal.D512.Basis.pre46).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre78_l1 : (Stage8Universal.D512.Basis.pre78).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre110_l1 : (Stage8Universal.D512.Basis.pre110).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre142_l1 : (Stage8Universal.D512.Basis.pre142).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre174_l1 : (Stage8Universal.D512.Basis.pre174).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
