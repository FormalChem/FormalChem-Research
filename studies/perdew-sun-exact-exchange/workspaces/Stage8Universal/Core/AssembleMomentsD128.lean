import Stage8Universal.Core.CachedColumns
import Stage8Universal.Core.MomentsD128_0
import Stage8Universal.Core.MomentsD128_32
import Stage8Universal.Core.MomentsD128_64
import Stage8Universal.Core.MomentsD128_96
import Stage8Universal.Core.MomentsD128_128
import Stage8Universal.Core.MomentsD128_160
import Stage8Universal.Core.MomentsD128_192
import Stage8Universal.Core.MomentsD128_224

namespace Stage8Universal.D128
open Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def moments := moments0 ++ moments16 ++ moments32 ++ moments48 ++ moments64 ++ moments80 ++ moments96 ++ moments112 ++ moments128 ++ moments144 ++ moments160 ++ moments176 ++ moments192 ++ moments208 ++ moments224 ++ moments240

theorem moments_eq :
    (List.range 255).map (momentPacked 128 576 1024 gramLines) = moments := by
  have h := moments_eq_0
  simp only [Nat.zero_add] at h
  rw [show 255 = 240+15 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 240 = 224+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 224 = 208+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 208 = 192+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 192 = 176+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 176 = 160+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 160 = 144+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 144 = 128+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 128 = 112+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 112 = 96+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 96 = 80+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 80 = 64+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 64 = 48+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 48 = 32+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 32 = 16+16 by rfl, List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, moments, h,
    moments_eq_16, moments_eq_32, moments_eq_48, moments_eq_64,
    moments_eq_80, moments_eq_96, moments_eq_112, moments_eq_128,
    moments_eq_144, moments_eq_160, moments_eq_176, moments_eq_192,
    moments_eq_208, moments_eq_224, moments_eq_240, List.append_assoc]

theorem check_gram {k : Nat} {xs : List Int}
    (h : cachedColumns 128 1024 weightDen moments k xs = true) :
    verifyColumns 128 576 1024 weightDen gramLines k xs = true := by
  rw [← cachedColumns_eq (by decide +kernel : 0 < 1024) (d := 128) moments_eq]
  exact h

def decode (v : Int) (j : Nat) := v / 2^(64*(129-j)) % 2^64 - 2^63

def within (v : Int) : Nat → Bool
  | 0 => true
  | j+1 => decide ((decode v j).natAbs ≤ 10 * 2^56) && within v j

end Stage8Universal.D128
