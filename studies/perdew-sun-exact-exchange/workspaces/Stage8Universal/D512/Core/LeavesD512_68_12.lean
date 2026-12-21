import Stage8Universal.D512.Core.BaseWord
namespace Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 3000000
set_option Elab.async false

theorem prep68_192 : Prepared 68 192 := Or.inl (by decide +kernel)
theorem prep68_193 : Prepared 68 193 := Or.inl (by decide +kernel)

end Stage8Universal.D512
