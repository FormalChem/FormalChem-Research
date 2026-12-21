import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_20
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre20_l1 : (Stage8Universal.D512.Basis.pre20).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre52_l1 : (Stage8Universal.D512.Basis.pre52).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre84_l1 : (Stage8Universal.D512.Basis.pre84).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre116_l1 : (Stage8Universal.D512.Basis.pre116).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre148_l1 : (Stage8Universal.D512.Basis.pre148).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre180_l1 : (Stage8Universal.D512.Basis.pre180).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
