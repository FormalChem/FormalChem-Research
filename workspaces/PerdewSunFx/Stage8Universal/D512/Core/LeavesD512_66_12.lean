import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep66_192 : Prepared 66 192 := Or.inl (by decide +kernel)
theorem prep66_193 : Prepared 66 193 := Or.inl (by decide +kernel)

end Stage8Universal.D512
