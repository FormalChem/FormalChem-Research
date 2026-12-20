import Stage8Universal.Core.MomentCache

namespace Stage8Universal.D128
open Core
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

def moments96 : List Int := [
  momentData 96, momentData 97, momentData 98, momentData 99,
  momentData 100, momentData 101, momentData 102, momentData 103,
  momentData 104, momentData 105, momentData 106, momentData 107,
  momentData 108, momentData 109, momentData 110, momentData 111]

theorem moments_eq_96 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (96+i)) =
      moments96 := by decide +kernel

def moments112 : List Int := [
  momentData 112, momentData 113, momentData 114, momentData 115,
  momentData 116, momentData 117, momentData 118, momentData 119,
  momentData 120, momentData 121, momentData 122, momentData 123,
  momentData 124, momentData 125, momentData 126, momentData 127]

theorem moments_eq_112 :
    (List.range 16).map (fun i => momentPacked 128 576 1024 gramLines (112+i)) =
      moments112 := by decide +kernel

end Stage8Universal.D128
