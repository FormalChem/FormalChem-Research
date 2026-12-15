import Lean

namespace RefinedBMV.AllNCubic.Interior

private def boxLcutTable : Array Nat := #[
  99, 89, 82, 77, 73, 69, 66, 64, 61, 59, 58, 56, 54, 53, 52, 50, 49, 48, 47, 46, 45,
  44, 43, 42, 41, 40, 39, 38, 38, 37, 36, 35, 35, 34, 34, 33, 33, 33, 33, 33, 32, 32,
  32, 32, 33, 33, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 36, 37, 37, 37,
  38, 38, 38, 38, 39, 39, 39, 39, 40, 40, 40, 40, 41, 41, 41, 41, 41, 42, 42, 42, 42,
  43, 43, 43, 43, 43, 44, 44, 44, 44, 44, 45, 45, 45, 46, 46, 47, 47, 47, 48, 48, 48,
  49, 49, 50, 50, 51, 51, 51, 52, 52, 53, 53, 54, 55, 55, 56, 56, 57, 58, 58, 59, 60,
  61, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 73, 75, 76, 79, 81, 83, 86, 90, 94, 99,
  105, 113, 122, 131, 133, 128, 119, 110, 103, 98, 93, 89, 86, 83, 81, 79, 77, 75, 74,
  72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 63, 62, 61, 61, 60, 60, 59, 59, 58, 58, 57,
  57, 56, 56, 55, 55, 55, 54, 54, 54, 53, 53, 53, 53, 52, 52, 52, 51, 51, 51, 51, 50,
  50, 50, 50, 50, 49, 49, 49, 49, 49, 48, 48, 48, 48, 48, 48, 47, 47, 47, 47, 47, 47,
  47, 46, 46, 46, 46, 46, 46, 46, 46, 45, 45, 45, 45, 45, 45, 45, 45, 45, 45, 44, 44,
  44, 44, 44, 44, 44, 44, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43,
  43, 43, 43, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 50, 50, 50,
  50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 51, 51, 51,
  51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51,
  51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 52, 52, 52, 52, 52,
  52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52, 52
]

def boxDataLcut (i : Nat) : Nat :=
  if i < 18 then 0 else boxLcutTable[i - 18]?.getD 0

private def boxKcutTable : Array Nat := #[
  280, 264, 250, 238, 230, 227, 225, 222, 220, 218, 216, 214, 213, 212, 211, 210, 210,
  210, 210, 210, 210, 210, 210, 211, 212, 215, 220, 224, 229, 234, 239, 243, 248, 253,
  257, 262, 266, 270, 275, 279, 283, 287, 291, 295, 298, 302, 306, 309
]

def boxDataKcut (i : Nat) : Nat :=
  if i < 5 then 0 else boxKcutTable[i - 5]?.getD 0

def boxMember (k l : Nat) : Bool :=
  decide (18 ≤ k ∧ 5 ≤ l ∧ 31 ≤ k+l ∧ (k < 392 ∨ l < 53) ∧
    (k < 392 → l < boxDataLcut k) ∧ (l < 53 → k < boxDataKcut l))

def boxDataRow (k : Nat) : List (Nat × Nat) :=
  ((List.range 133).filter (boxMember k)).map (Prod.mk k)

def phase4aBoxPairs := (List.range 392).flatMap boxDataRow

private def blockLength (s n : Nat) := ((List.range' s n).flatMap boxDataRow).length

private theorem blockLength_add (s m n : Nat) :
    blockLength s (m+n) = blockLength s m + blockLength (s+m) n := by
  simp only [blockLength, ← List.length_append, ← List.flatMap_append, List.range'_append_1]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem block0 : blockLength 0 8 = 0 := by decide +kernel
private theorem block8 : blockLength 8 8 = 0 := by decide +kernel
private theorem block16 : blockLength 16 8 = 426 := by decide +kernel
private theorem block24 : blockLength 24 8 = 428 := by decide +kernel
private theorem block32 : blockLength 32 8 = 341 := by decide +kernel
private theorem block40 : blockLength 40 8 = 278 := by decide +kernel
private theorem block48 : blockLength 48 8 = 233 := by decide +kernel
private theorem block56 : blockLength 56 8 = 220 := by decide +kernel
private theorem block64 : blockLength 64 8 = 231 := by decide +kernel
private theorem block72 : blockLength 72 8 = 248 := by decide +kernel
private theorem block80 : blockLength 80 8 = 266 := by decide +kernel
private theorem block88 : blockLength 88 8 = 282 := by decide +kernel
private theorem block96 : blockLength 96 8 = 296 := by decide +kernel
private theorem block104 : blockLength 104 8 = 309 := by decide +kernel
private theorem block112 : blockLength 112 8 = 328 := by decide +kernel
private theorem block120 : blockLength 120 8 = 353 := by decide +kernel
private theorem block128 : blockLength 128 8 = 381 := by decide +kernel
private theorem block136 : blockLength 136 8 = 419 := by decide +kernel
private theorem block144 : blockLength 144 8 = 469 := by decide +kernel
private theorem block152 : blockLength 152 8 = 554 := by decide +kernel
private theorem block160 : blockLength 160 8 = 752 := by decide +kernel
private theorem block168 : blockLength 168 8 = 875 := by decide +kernel
private theorem block176 : blockLength 176 8 = 604 := by decide +kernel
private theorem block184 : blockLength 184 8 = 508 := by decide +kernel
private theorem block192 : blockLength 192 8 = 454 := by decide +kernel
private theorem block200 : blockLength 200 8 = 420 := by decide +kernel
private theorem block208 : blockLength 208 8 = 321 := by decide +kernel
private theorem block216 : blockLength 216 8 = 231 := by decide +kernel
private theorem block224 : blockLength 224 8 = 174 := by decide +kernel
private theorem block232 : blockLength 232 8 = 138 := by decide +kernel
private theorem block240 : blockLength 240 8 = 108 := by decide +kernel
private theorem block248 : blockLength 248 8 = 79 := by decide +kernel
private theorem block256 : blockLength 256 8 = 55 := by decide +kernel
private theorem block264 : blockLength 264 8 = 26 := by decide +kernel
private theorem block272 : blockLength 272 8 = 11 := by decide +kernel
private theorem block280 : blockLength 280 8 = 0 := by decide +kernel
private theorem block288 : blockLength 288 8 = 0 := by decide +kernel
private theorem block296 : blockLength 296 8 = 0 := by decide +kernel
private theorem block304 : blockLength 304 8 = 0 := by decide +kernel
private theorem block312 : blockLength 312 8 = 0 := by decide +kernel
private theorem block320 : blockLength 320 8 = 0 := by decide +kernel
private theorem block328 : blockLength 328 8 = 0 := by decide +kernel
private theorem block336 : blockLength 336 8 = 0 := by decide +kernel
private theorem block344 : blockLength 344 8 = 0 := by decide +kernel
private theorem block352 : blockLength 352 8 = 0 := by decide +kernel
private theorem block360 : blockLength 360 8 = 0 := by decide +kernel
private theorem block368 : blockLength 368 8 = 0 := by decide +kernel
private theorem block376 : blockLength 376 8 = 0 := by decide +kernel
private theorem block384 : blockLength 384 8 = 0 := by decide +kernel

private theorem blockTotal (T : Nat → Nat → Nat)
    (hadd : ∀ s m n, T s (m+n) = T s m + T (s+m) n)
    (h0 : T 0 8 = 0)
    (h8 : T 8 8 = 0)
    (h16 : T 16 8 = 426)
    (h24 : T 24 8 = 428)
    (h32 : T 32 8 = 341)
    (h40 : T 40 8 = 278)
    (h48 : T 48 8 = 233)
    (h56 : T 56 8 = 220)
    (h64 : T 64 8 = 231)
    (h72 : T 72 8 = 248)
    (h80 : T 80 8 = 266)
    (h88 : T 88 8 = 282)
    (h96 : T 96 8 = 296)
    (h104 : T 104 8 = 309)
    (h112 : T 112 8 = 328)
    (h120 : T 120 8 = 353)
    (h128 : T 128 8 = 381)
    (h136 : T 136 8 = 419)
    (h144 : T 144 8 = 469)
    (h152 : T 152 8 = 554)
    (h160 : T 160 8 = 752)
    (h168 : T 168 8 = 875)
    (h176 : T 176 8 = 604)
    (h184 : T 184 8 = 508)
    (h192 : T 192 8 = 454)
    (h200 : T 200 8 = 420)
    (h208 : T 208 8 = 321)
    (h216 : T 216 8 = 231)
    (h224 : T 224 8 = 174)
    (h232 : T 232 8 = 138)
    (h240 : T 240 8 = 108)
    (h248 : T 248 8 = 79)
    (h256 : T 256 8 = 55)
    (h264 : T 264 8 = 26)
    (h272 : T 272 8 = 11)
    (h280 : T 280 8 = 0)
    (h288 : T 288 8 = 0)
    (h296 : T 296 8 = 0)
    (h304 : T 304 8 = 0)
    (h312 : T 312 8 = 0)
    (h320 : T 320 8 = 0)
    (h328 : T 328 8 = 0)
    (h336 : T 336 8 = 0)
    (h344 : T 344 8 = 0)
    (h352 : T 352 8 = 0)
    (h360 : T 360 8 = 0)
    (h368 : T 368 8 = 0)
    (h376 : T 376 8 = 0)
    (h384 : T 384 8 = 0)
    : T 0 392 = 10818 := by
  rw [show T 0 392 = T 0 8 + T 8 384 from hadd 0 8 384, h0]
  rw [show T 8 384 = T 8 8 + T 16 376 from hadd 8 8 376, h8]
  rw [show T 16 376 = T 16 8 + T 24 368 from hadd 16 8 368, h16]
  rw [show T 24 368 = T 24 8 + T 32 360 from hadd 24 8 360, h24]
  rw [show T 32 360 = T 32 8 + T 40 352 from hadd 32 8 352, h32]
  rw [show T 40 352 = T 40 8 + T 48 344 from hadd 40 8 344, h40]
  rw [show T 48 344 = T 48 8 + T 56 336 from hadd 48 8 336, h48]
  rw [show T 56 336 = T 56 8 + T 64 328 from hadd 56 8 328, h56]
  rw [show T 64 328 = T 64 8 + T 72 320 from hadd 64 8 320, h64]
  rw [show T 72 320 = T 72 8 + T 80 312 from hadd 72 8 312, h72]
  rw [show T 80 312 = T 80 8 + T 88 304 from hadd 80 8 304, h80]
  rw [show T 88 304 = T 88 8 + T 96 296 from hadd 88 8 296, h88]
  rw [show T 96 296 = T 96 8 + T 104 288 from hadd 96 8 288, h96]
  rw [show T 104 288 = T 104 8 + T 112 280 from hadd 104 8 280, h104]
  rw [show T 112 280 = T 112 8 + T 120 272 from hadd 112 8 272, h112]
  rw [show T 120 272 = T 120 8 + T 128 264 from hadd 120 8 264, h120]
  rw [show T 128 264 = T 128 8 + T 136 256 from hadd 128 8 256, h128]
  rw [show T 136 256 = T 136 8 + T 144 248 from hadd 136 8 248, h136]
  rw [show T 144 248 = T 144 8 + T 152 240 from hadd 144 8 240, h144]
  rw [show T 152 240 = T 152 8 + T 160 232 from hadd 152 8 232, h152]
  rw [show T 160 232 = T 160 8 + T 168 224 from hadd 160 8 224, h160]
  rw [show T 168 224 = T 168 8 + T 176 216 from hadd 168 8 216, h168]
  rw [show T 176 216 = T 176 8 + T 184 208 from hadd 176 8 208, h176]
  rw [show T 184 208 = T 184 8 + T 192 200 from hadd 184 8 200, h184]
  rw [show T 192 200 = T 192 8 + T 200 192 from hadd 192 8 192, h192]
  rw [show T 200 192 = T 200 8 + T 208 184 from hadd 200 8 184, h200]
  rw [show T 208 184 = T 208 8 + T 216 176 from hadd 208 8 176, h208]
  rw [show T 216 176 = T 216 8 + T 224 168 from hadd 216 8 168, h216]
  rw [show T 224 168 = T 224 8 + T 232 160 from hadd 224 8 160, h224]
  rw [show T 232 160 = T 232 8 + T 240 152 from hadd 232 8 152, h232]
  rw [show T 240 152 = T 240 8 + T 248 144 from hadd 240 8 144, h240]
  rw [show T 248 144 = T 248 8 + T 256 136 from hadd 248 8 136, h248]
  rw [show T 256 136 = T 256 8 + T 264 128 from hadd 256 8 128, h256]
  rw [show T 264 128 = T 264 8 + T 272 120 from hadd 264 8 120, h264]
  rw [show T 272 120 = T 272 8 + T 280 112 from hadd 272 8 112, h272]
  rw [show T 280 112 = T 280 8 + T 288 104 from hadd 280 8 104, h280]
  rw [show T 288 104 = T 288 8 + T 296 96 from hadd 288 8 96, h288]
  rw [show T 296 96 = T 296 8 + T 304 88 from hadd 296 8 88, h296]
  rw [show T 304 88 = T 304 8 + T 312 80 from hadd 304 8 80, h304]
  rw [show T 312 80 = T 312 8 + T 320 72 from hadd 312 8 72, h312]
  rw [show T 320 72 = T 320 8 + T 328 64 from hadd 320 8 64, h320]
  rw [show T 328 64 = T 328 8 + T 336 56 from hadd 328 8 56, h328]
  rw [show T 336 56 = T 336 8 + T 344 48 from hadd 336 8 48, h336]
  rw [show T 344 48 = T 344 8 + T 352 40 from hadd 344 8 40, h344]
  rw [show T 352 40 = T 352 8 + T 360 32 from hadd 352 8 32, h352]
  rw [show T 360 32 = T 360 8 + T 368 24 from hadd 360 8 24, h360]
  rw [show T 368 24 = T 368 8 + T 376 16 from hadd 368 8 16, h368]
  rw [show T 376 16 = T 376 8 + T 384 8 from hadd 376 8 8, h376]
  rw [h384]

theorem box_list_count : phase4aBoxPairs.length = 10818 := by
  rw [phase4aBoxPairs,List.range_eq_range']
  exact blockTotal blockLength blockLength_add
    block0 block8 block16 block24 block32 block40 block48
    block56 block64 block72 block80 block88 block96 block104
    block112 block120 block128 block136 block144 block152 block160
    block168 block176 block184 block192 block200 block208 block216
    block224 block232 block240 block248 block256 block264 block272
    block280 block288 block296 block304 block312 block320 block328
    block336 block344 block352 block360 block368 block376 block384

end RefinedBMV.AllNCubic.Interior
