import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_19
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre19_l1 : (Stage8Universal.D512.Basis.pre19).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre51_l1 : (Stage8Universal.D512.Basis.pre51).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre83_l1 : (Stage8Universal.D512.Basis.pre83).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre115_l1 : (Stage8Universal.D512.Basis.pre115).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre147_l1 : (Stage8Universal.D512.Basis.pre147).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre179_l1 : (Stage8Universal.D512.Basis.pre179).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
