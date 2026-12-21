import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_18
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre18_l1 : (Stage8Universal.D512.Basis.pre18).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre50_l1 : (Stage8Universal.D512.Basis.pre50).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre82_l1 : (Stage8Universal.D512.Basis.pre82).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre114_l1 : (Stage8Universal.D512.Basis.pre114).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre146_l1 : (Stage8Universal.D512.Basis.pre146).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre178_l1 : (Stage8Universal.D512.Basis.pre178).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
