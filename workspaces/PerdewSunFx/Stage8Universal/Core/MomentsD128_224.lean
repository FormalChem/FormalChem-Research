import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments224 : List Int := [
  momentData 224, momentData 225, momentData 226, momentData 227,
  momentData 228, momentData 229, momentData 230, momentData 231,
  momentData 232, momentData 233, momentData 234, momentData 235,
  momentData 236, momentData 237, momentData 238, momentData 239]

theorem moments_eq_224 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (224+i)) =
      moments224 := by decide +kernel

def moments240 : List Int := [
  momentData 240, momentData 241, momentData 242, momentData 243,
  momentData 244, momentData 245, momentData 246, momentData 247,
  momentData 248, momentData 249, momentData 250, momentData 251,
  momentData 252, momentData 253, momentData 254]

theorem moments_eq_240 :
    (List.range 15).map (fun i => momentPacked 128 576 1024 gramLines (240+i)) =
      moments240 := by decide +kernel

end Stage8Universal.D128
