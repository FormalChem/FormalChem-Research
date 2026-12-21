import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_21
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre21_l1 : (Stage8Universal.D512.Basis.pre21).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre53_l1 : (Stage8Universal.D512.Basis.pre53).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre85_l1 : (Stage8Universal.D512.Basis.pre85).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre117_l1 : (Stage8Universal.D512.Basis.pre117).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre149_l1 : (Stage8Universal.D512.Basis.pre149).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre181_l1 : (Stage8Universal.D512.Basis.pre181).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
