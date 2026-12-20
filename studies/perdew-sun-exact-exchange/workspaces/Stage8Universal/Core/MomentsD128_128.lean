import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments128 : List Int := [
  momentData 128, momentData 129, momentData 130, momentData 131,
  momentData 132, momentData 133, momentData 134, momentData 135,
  momentData 136, momentData 137, momentData 138, momentData 139,
  momentData 140, momentData 141, momentData 142, momentData 143]

theorem moments_eq_128 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (128+i)) =
      moments128 := by decide +kernel

def moments144 : List Int := [
  momentData 144, momentData 145, momentData 146, momentData 147,
  momentData 148, momentData 149, momentData 150, momentData 151,
  momentData 152, momentData 153, momentData 154, momentData 155,
  momentData 156, momentData 157, momentData 158, momentData 159]

theorem moments_eq_144 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (144+i)) =
      moments144 := by decide +kernel

end Stage8Universal.D128
