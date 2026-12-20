import Stage8Universal.D512.Core.Matrix

namespace Stage8Universal.D512.Basis
open Core.Contraction
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option exponentiation.threshold 100000
set_option Elab.async false

theorem row512_ok : agrees 512 = true := by decide +kernel
theorem row513_ok : agrees 513 = true := by decide +kernel

end Stage8Universal.D512.Basis
