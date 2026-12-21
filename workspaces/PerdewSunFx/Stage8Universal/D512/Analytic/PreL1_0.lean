import Stage8Universal.D512.Analytic.PreL1Base
import Stage8Universal.D512.Core.AxesD512_0
namespace Stage8Universal.D512.Basis.AxisCheck
open Core Contraction
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem pre0_l1 : (Stage8Universal.D512.Basis.pre0).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre32_l1 : (Stage8Universal.D512.Basis.pre32).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre64_l1 : (Stage8Universal.D512.Basis.pre64).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre96_l1 : (Stage8Universal.D512.Basis.pre96).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre128_l1 : (Stage8Universal.D512.Basis.pre128).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre160_l1 : (Stage8Universal.D512.Basis.pre160).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

theorem pre192_l1 : (Stage8Universal.D512.Basis.pre192).all (fun r => decide (rowL1 r ≤ 2^63)) = true := by
  decide +kernel

end Stage8Universal.D512.Basis.AxisCheck
