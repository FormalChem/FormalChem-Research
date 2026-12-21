import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_8
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre8_l1 : (Stage8Universal.D512.Basis.pre8).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre40_l1 : (Stage8Universal.D512.Basis.pre40).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre72_l1 : (Stage8Universal.D512.Basis.pre72).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre104_l1 : (Stage8Universal.D512.Basis.pre104).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre136_l1 : (Stage8Universal.D512.Basis.pre136).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre168_l1 : (Stage8Universal.D512.Basis.pre168).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
