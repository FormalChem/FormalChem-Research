import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_11
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre11_l1 : (Stage8Universal.D512.Basis.pre11).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre43_l1 : (Stage8Universal.D512.Basis.pre43).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre75_l1 : (Stage8Universal.D512.Basis.pre75).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre107_l1 : (Stage8Universal.D512.Basis.pre107).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre139_l1 : (Stage8Universal.D512.Basis.pre139).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre171_l1 : (Stage8Universal.D512.Basis.pre171).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
