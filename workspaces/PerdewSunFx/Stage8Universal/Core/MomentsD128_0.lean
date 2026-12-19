import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments0 : List Int := [
  momentData 0, momentData 1, momentData 2, momentData 3,
  momentData 4, momentData 5, momentData 6, momentData 7,
  momentData 8, momentData 9, momentData 10, momentData 11,
  momentData 12, momentData 13, momentData 14, momentData 15]

theorem moments_eq_0 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (0+i)) =
      moments0 := by decide +kernel

def moments16 : List Int := [
  momentData 16, momentData 17, momentData 18, momentData 19,
  momentData 20, momentData 21, momentData 22, momentData 23,
  momentData 24, momentData 25, momentData 26, momentData 27,
  momentData 28, momentData 29, momentData 30, momentData 31]

theorem moments_eq_16 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (16+i)) =
      moments16 := by decide +kernel

end Stage8Universal.D128
