import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_4
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre4_l1 : (Stage8Universal.D512.Basis.pre4).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre36_l1 : (Stage8Universal.D512.Basis.pre36).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre68_l1 : (Stage8Universal.D512.Basis.pre68).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre100_l1 : (Stage8Universal.D512.Basis.pre100).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre132_l1 : (Stage8Universal.D512.Basis.pre132).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre164_l1 : (Stage8Universal.D512.Basis.pre164).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
