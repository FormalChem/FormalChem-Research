import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments32 : List Int := [
  momentData 32, momentData 33, momentData 34, momentData 35,
  momentData 36, momentData 37, momentData 38, momentData 39,
  momentData 40, momentData 41, momentData 42, momentData 43,
  momentData 44, momentData 45, momentData 46, momentData 47]

theorem moments_eq_32 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (32+i)) =
      moments32 := by decide +kernel

def moments48 : List Int := [
  momentData 48, momentData 49, momentData 50, momentData 51,
  momentData 52, momentData 53, momentData 54, momentData 55,
  momentData 56, momentData 57, momentData 58, momentData 59,
  momentData 60, momentData 61, momentData 62, momentData 63]

theorem moments_eq_48 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (48+i)) =
      moments48 := by decide +kernel

end Stage8Universal.D128
