import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_6
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre6_l1 : (Stage8Universal.D512.Basis.pre6).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre38_l1 : (Stage8Universal.D512.Basis.pre38).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre70_l1 : (Stage8Universal.D512.Basis.pre70).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre102_l1 : (Stage8Universal.D512.Basis.pre102).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre134_l1 : (Stage8Universal.D512.Basis.pre134).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre166_l1 : (Stage8Universal.D512.Basis.pre166).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
