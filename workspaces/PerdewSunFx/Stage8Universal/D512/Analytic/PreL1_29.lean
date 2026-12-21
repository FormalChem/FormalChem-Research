import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_29
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre29_l1 : (Stage8Universal.D512.Basis.pre29).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre61_l1 : (Stage8Universal.D512.Basis.pre61).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre93_l1 : (Stage8Universal.D512.Basis.pre93).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre125_l1 : (Stage8Universal.D512.Basis.pre125).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre157_l1 : (Stage8Universal.D512.Basis.pre157).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre189_l1 : (Stage8Universal.D512.Basis.pre189).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
