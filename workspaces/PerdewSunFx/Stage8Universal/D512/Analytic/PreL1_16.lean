import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_16
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre16_l1 : (Stage8Universal.D512.Basis.pre16).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre48_l1 : (Stage8Universal.D512.Basis.pre48).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre80_l1 : (Stage8Universal.D512.Basis.pre80).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre112_l1 : (Stage8Universal.D512.Basis.pre112).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre144_l1 : (Stage8Universal.D512.Basis.pre144).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre176_l1 : (Stage8Universal.D512.Basis.pre176).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
