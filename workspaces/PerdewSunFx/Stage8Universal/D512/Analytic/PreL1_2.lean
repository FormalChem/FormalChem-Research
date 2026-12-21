import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_2
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre2_l1 : (Stage8Universal.D512.Basis.pre2).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre34_l1 : (Stage8Universal.D512.Basis.pre34).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre66_l1 : (Stage8Universal.D512.Basis.pre66).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre98_l1 : (Stage8Universal.D512.Basis.pre98).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre130_l1 : (Stage8Universal.D512.Basis.pre130).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre162_l1 : (Stage8Universal.D512.Basis.pre162).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
