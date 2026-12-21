import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_27
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre27_l1 : (Stage8Universal.D512.Basis.pre27).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre59_l1 : (Stage8Universal.D512.Basis.pre59).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre91_l1 : (Stage8Universal.D512.Basis.pre91).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre123_l1 : (Stage8Universal.D512.Basis.pre123).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre155_l1 : (Stage8Universal.D512.Basis.pre155).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre187_l1 : (Stage8Universal.D512.Basis.pre187).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
