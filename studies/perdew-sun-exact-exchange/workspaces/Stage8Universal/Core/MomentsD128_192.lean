import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments192 : List Int := [
  momentData 192, momentData 193, momentData 194, momentData 195,
  momentData 196, momentData 197, momentData 198, momentData 199,
  momentData 200, momentData 201, momentData 202, momentData 203,
  momentData 204, momentData 205, momentData 206, momentData 207]

theorem moments_eq_192 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (192+i)) =
      moments192 := by decide +kernel

def moments208 : List Int := [
  momentData 208, momentData 209, momentData 210, momentData 211,
  momentData 212, momentData 213, momentData 214, momentData 215,
  momentData 216, momentData 217, momentData 218, momentData 219,
  momentData 220, momentData 221, momentData 222, momentData 223]

theorem moments_eq_208 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (208+i)) =
      moments208 := by decide +kernel

end Stage8Universal.D128
