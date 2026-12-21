import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_31
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre31_l1 : (Stage8Universal.D512.Basis.pre31).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre63_l1 : (Stage8Universal.D512.Basis.pre63).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre95_l1 : (Stage8Universal.D512.Basis.pre95).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre127_l1 : (Stage8Universal.D512.Basis.pre127).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre159_l1 : (Stage8Universal.D512.Basis.pre159).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre191_l1 : (Stage8Universal.D512.Basis.pre191).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
