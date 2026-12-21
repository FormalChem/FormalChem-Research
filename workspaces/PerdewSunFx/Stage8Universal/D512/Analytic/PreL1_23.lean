import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_23
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre23_l1 : (Stage8Universal.D512.Basis.pre23).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre55_l1 : (Stage8Universal.D512.Basis.pre55).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre87_l1 : (Stage8Universal.D512.Basis.pre87).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre119_l1 : (Stage8Universal.D512.Basis.pre119).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre151_l1 : (Stage8Universal.D512.Basis.pre151).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre183_l1 : (Stage8Universal.D512.Basis.pre183).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
