import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_7
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre7_l1 : (Stage8Universal.D512.Basis.pre7).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre39_l1 : (Stage8Universal.D512.Basis.pre39).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre71_l1 : (Stage8Universal.D512.Basis.pre71).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre103_l1 : (Stage8Universal.D512.Basis.pre103).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre135_l1 : (Stage8Universal.D512.Basis.pre135).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre167_l1 : (Stage8Universal.D512.Basis.pre167).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
