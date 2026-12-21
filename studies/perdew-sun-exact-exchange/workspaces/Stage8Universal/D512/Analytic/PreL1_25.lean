import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_25
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre25_l1 : (Stage8Universal.D512.Basis.pre25).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre57_l1 : (Stage8Universal.D512.Basis.pre57).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre89_l1 : (Stage8Universal.D512.Basis.pre89).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre121_l1 : (Stage8Universal.D512.Basis.pre121).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre153_l1 : (Stage8Universal.D512.Basis.pre153).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre185_l1 : (Stage8Universal.D512.Basis.pre185).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
