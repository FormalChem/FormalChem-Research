import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_5
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre5_l1 : (Stage8Universal.D512.Basis.pre5).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre37_l1 : (Stage8Universal.D512.Basis.pre37).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre69_l1 : (Stage8Universal.D512.Basis.pre69).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre101_l1 : (Stage8Universal.D512.Basis.pre101).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre133_l1 : (Stage8Universal.D512.Basis.pre133).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre165_l1 : (Stage8Universal.D512.Basis.pre165).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
