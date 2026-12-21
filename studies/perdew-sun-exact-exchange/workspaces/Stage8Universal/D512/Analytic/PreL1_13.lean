import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_13
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre13_l1 : (Stage8Universal.D512.Basis.pre13).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre45_l1 : (Stage8Universal.D512.Basis.pre45).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre77_l1 : (Stage8Universal.D512.Basis.pre77).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre109_l1 : (Stage8Universal.D512.Basis.pre109).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre141_l1 : (Stage8Universal.D512.Basis.pre141).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre173_l1 : (Stage8Universal.D512.Basis.pre173).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
