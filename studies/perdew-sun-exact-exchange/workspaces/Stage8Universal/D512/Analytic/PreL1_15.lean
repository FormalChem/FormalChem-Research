import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_15
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre15_l1 : (Stage8Universal.D512.Basis.pre15).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre47_l1 : (Stage8Universal.D512.Basis.pre47).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre79_l1 : (Stage8Universal.D512.Basis.pre79).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre111_l1 : (Stage8Universal.D512.Basis.pre111).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre143_l1 : (Stage8Universal.D512.Basis.pre143).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre175_l1 : (Stage8Universal.D512.Basis.pre175).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
