import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_22
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre22_l1 : (Stage8Universal.D512.Basis.pre22).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre54_l1 : (Stage8Universal.D512.Basis.pre54).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre86_l1 : (Stage8Universal.D512.Basis.pre86).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre118_l1 : (Stage8Universal.D512.Basis.pre118).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre150_l1 : (Stage8Universal.D512.Basis.pre150).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre182_l1 : (Stage8Universal.D512.Basis.pre182).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
