import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_3
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre3_l1 : (Stage8Universal.D512.Basis.pre3).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre35_l1 : (Stage8Universal.D512.Basis.pre35).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre67_l1 : (Stage8Universal.D512.Basis.pre67).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre99_l1 : (Stage8Universal.D512.Basis.pre99).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre131_l1 : (Stage8Universal.D512.Basis.pre131).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre163_l1 : (Stage8Universal.D512.Basis.pre163).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
