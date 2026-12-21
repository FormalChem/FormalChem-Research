import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_1
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre1_l1 : (Stage8Universal.D512.Basis.pre1).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre33_l1 : (Stage8Universal.D512.Basis.pre33).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre65_l1 : (Stage8Universal.D512.Basis.pre65).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre97_l1 : (Stage8Universal.D512.Basis.pre97).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre129_l1 : (Stage8Universal.D512.Basis.pre129).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre161_l1 : (Stage8Universal.D512.Basis.pre161).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre193_l1 : (Stage8Universal.D512.Basis.pre193).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
