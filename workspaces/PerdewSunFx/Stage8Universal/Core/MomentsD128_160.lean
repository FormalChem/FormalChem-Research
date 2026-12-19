import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments160 : List Int := [
  momentData 160, momentData 161, momentData 162, momentData 163,
  momentData 164, momentData 165, momentData 166, momentData 167,
  momentData 168, momentData 169, momentData 170, momentData 171,
  momentData 172, momentData 173, momentData 174, momentData 175]

theorem moments_eq_160 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (160+i)) =
      moments160 := by decide +kernel

def moments176 : List Int := [
  momentData 176, momentData 177, momentData 178, momentData 179,
  momentData 180, momentData 181, momentData 182, momentData 183,
  momentData 184, momentData 185, momentData 186, momentData 187,
  momentData 188, momentData 189, momentData 190, momentData 191]

theorem moments_eq_176 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (176+i)) =
      moments176 := by decide +kernel

end Stage8Universal.D128
