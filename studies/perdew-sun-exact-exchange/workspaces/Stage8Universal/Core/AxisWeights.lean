import Stage8Universal.Core.AxisWitness
namespace Stage8Universal.D128.Basis.AxisCheck
open Core
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 50000
def ws : List (Nat × Int) := basisWeights

def weightOK (p : Nat) :=
  ws[p]? == some (weights p) && bounded (bern p) 61 (2^97)
theorem w0 : weightOK 0 = true := by decide +kernel
theorem w1 : weightOK 1 = true := by decide +kernel
theorem w2 : weightOK 2 = true := by decide +kernel
theorem w3 : weightOK 3 = true := by decide +kernel
theorem w4 : weightOK 4 = true := by decide +kernel
theorem w5 : weightOK 5 = true := by decide +kernel
theorem w6 : weightOK 6 = true := by decide +kernel
theorem w7 : weightOK 7 = true := by decide +kernel
theorem w8 : weightOK 8 = true := by decide +kernel
theorem w9 : weightOK 9 = true := by decide +kernel
theorem w10 : weightOK 10 = true := by decide +kernel
theorem w11 : weightOK 11 = true := by decide +kernel
theorem w12 : weightOK 12 = true := by decide +kernel
theorem w13 : weightOK 13 = true := by decide +kernel
theorem w14 : weightOK 14 = true := by decide +kernel
theorem w15 : weightOK 15 = true := by decide +kernel
theorem w16 : weightOK 16 = true := by decide +kernel
theorem w17 : weightOK 17 = true := by decide +kernel
theorem w18 : weightOK 18 = true := by decide +kernel
theorem w19 : weightOK 19 = true := by decide +kernel
theorem w20 : weightOK 20 = true := by decide +kernel
theorem w21 : weightOK 21 = true := by decide +kernel
theorem w22 : weightOK 22 = true := by decide +kernel
theorem w23 : weightOK 23 = true := by decide +kernel
theorem w24 : weightOK 24 = true := by decide +kernel
theorem w25 : weightOK 25 = true := by decide +kernel
theorem w26 : weightOK 26 = true := by decide +kernel
theorem w27 : weightOK 27 = true := by decide +kernel
theorem w28 : weightOK 28 = true := by decide +kernel
theorem w29 : weightOK 29 = true := by decide +kernel
theorem w30 : weightOK 30 = true := by decide +kernel
theorem w31 : weightOK 31 = true := by decide +kernel
theorem w32 : weightOK 32 = true := by decide +kernel
theorem w33 : weightOK 33 = true := by decide +kernel
theorem w34 : weightOK 34 = true := by decide +kernel
theorem w35 : weightOK 35 = true := by decide +kernel
theorem w36 : weightOK 36 = true := by decide +kernel
theorem w37 : weightOK 37 = true := by decide +kernel
theorem w38 : weightOK 38 = true := by decide +kernel
theorem w39 : weightOK 39 = true := by decide +kernel
theorem w40 : weightOK 40 = true := by decide +kernel
theorem w41 : weightOK 41 = true := by decide +kernel
theorem w42 : weightOK 42 = true := by decide +kernel
theorem w43 : weightOK 43 = true := by decide +kernel
theorem w44 : weightOK 44 = true := by decide +kernel
theorem w45 : weightOK 45 = true := by decide +kernel
theorem w46 : weightOK 46 = true := by decide +kernel
theorem w47 : weightOK 47 = true := by decide +kernel
theorem w48 : weightOK 48 = true := by decide +kernel
theorem w49 : weightOK 49 = true := by decide +kernel
theorem w50 : weightOK 50 = true := by decide +kernel
theorem w51 : weightOK 51 = true := by decide +kernel
theorem w52 : weightOK 52 = true := by decide +kernel
theorem w53 : weightOK 53 = true := by decide +kernel
theorem w54 : weightOK 54 = true := by decide +kernel
theorem w55 : weightOK 55 = true := by decide +kernel
theorem w56 : weightOK 56 = true := by decide +kernel
theorem w57 : weightOK 57 = true := by decide +kernel
theorem w58 : weightOK 58 = true := by decide +kernel
theorem w59 : weightOK 59 = true := by decide +kernel
theorem w60 : weightOK 60 = true := by decide +kernel
theorem weights_ok : every weightOK 61 = true := by
  simp only [every, Bool.and_eq_true, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, and_self]
