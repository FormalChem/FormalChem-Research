import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_17
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre17_l1 : (Stage8Universal.D512.Basis.pre17).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre49_l1 : (Stage8Universal.D512.Basis.pre49).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre81_l1 : (Stage8Universal.D512.Basis.pre81).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre113_l1 : (Stage8Universal.D512.Basis.pre113).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre145_l1 : (Stage8Universal.D512.Basis.pre145).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre177_l1 : (Stage8Universal.D512.Basis.pre177).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
