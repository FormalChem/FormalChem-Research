import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments64 : List Int := [
  momentData 64, momentData 65, momentData 66, momentData 67,
  momentData 68, momentData 69, momentData 70, momentData 71,
  momentData 72, momentData 73, momentData 74, momentData 75,
  momentData 76, momentData 77, momentData 78, momentData 79]

theorem moments_eq_64 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (64+i)) =
      moments64 := by decide +kernel

def moments80 : List Int := [
  momentData 80, momentData 81, momentData 82, momentData 83,
  momentData 84, momentData 85, momentData 86, momentData 87,
  momentData 88, momentData 89, momentData 90, momentData 91,
  momentData 92, momentData 93, momentData 94, momentData 95]

theorem moments_eq_80 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (80+i)) =
      moments80 := by decide +kernel

end Stage8Universal.D128
