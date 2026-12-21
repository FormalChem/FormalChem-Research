import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_9
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre9_l1 : (Stage8Universal.D512.Basis.pre9).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre41_l1 : (Stage8Universal.D512.Basis.pre41).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre73_l1 : (Stage8Universal.D512.Basis.pre73).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre105_l1 : (Stage8Universal.D512.Basis.pre105).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre137_l1 : (Stage8Universal.D512.Basis.pre137).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre169_l1 : (Stage8Universal.D512.Basis.pre169).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
