module

public import FormalChemResearch.UniversalIonization.Blocks

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate

def data3 : Data := ⟨3, 4327/5000, 12,
  [(127/2500, 153/25), (81/5000, 278/25), (51/10000, 414/25), (13/10000, 553/25)]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def part3_0 : List ℚ := [1/16, 3/32, 1/8, 9/64, 5/32]
theorem part3_0_ok : block data3 (5/32) (0) part3_0 = true := by
  decide +kernel

def part3_1 : List ℚ := [21/128, 11/64, 23/128, 3/16, 25/128]
theorem part3_1_ok : block data3 (25/128) (5/32) part3_1 = true := by
  decide +kernel

def part3_2 : List ℚ := [13/64, 27/128, 7/32, 15/64, 1/4]
theorem part3_2_ok : block data3 (1/4) (25/128) part3_2 = true := by
  decide +kernel

def part3_3 : List ℚ := [17/64, 9/32, 37/128, 19/64, 39/128]
theorem part3_3_ok : block data3 (39/128) (1/4) part3_3 = true := by
  decide +kernel

def part3_4 : List ℚ := [5/16, 41/128, 21/64, 43/128, 11/32]
theorem part3_4_ok : block data3 (11/32) (39/128) part3_4 = true := by
  decide +kernel

def part3_5 : List ℚ := [45/128, 23/64, 47/128, 3/8, 49/128]
theorem part3_5_ok : block data3 (49/128) (11/32) part3_5 = true := by
  decide +kernel

def part3_6 : List ℚ := [25/64, 13/32, 27/64, 7/16, 29/64]
theorem part3_6_ok : block data3 (29/64) (49/128) part3_6 = true := by
  decide +kernel

def part3_7 : List ℚ := [15/32, 31/64, 1/2, 33/64, 67/128]
theorem part3_7_ok : block data3 (67/128) (29/64) part3_7 = true := by
  decide +kernel

def part3_8 : List ℚ := [17/32, 69/128, 35/64, 71/128, 9/16]
theorem part3_8_ok : block data3 (9/16) (67/128) part3_8 = true := by
  decide +kernel

def part3_9 : List ℚ := [73/128, 37/64, 75/128, 19/32, 77/128]
theorem part3_9_ok : block data3 (77/128) (9/16) part3_9 = true := by
  decide +kernel

def part3_10 : List ℚ := [39/64, 79/128, 5/8, 81/128, 41/64]
theorem part3_10_ok : block data3 (41/64) (77/128) part3_10 = true := by
  decide +kernel

def part3_11 : List ℚ := [83/128, 21/32, 85/128, 43/64, 87/128]
theorem part3_11_ok : block data3 (87/128) (41/64) part3_11 = true := by
  decide +kernel

def part3_12 : List ℚ := [11/16, 89/128, 45/64, 91/128, 23/32]
theorem part3_12_ok : block data3 (23/32) (87/128) part3_12 = true := by
  decide +kernel

def part3_13 : List ℚ := [93/128, 47/64, 95/128, 3/4, 97/128]
theorem part3_13_ok : block data3 (97/128) (23/32) part3_13 = true := by
  decide +kernel

def part3_14 : List ℚ := [49/64, 25/32, 51/64, 13/16, 53/64]
theorem part3_14_ok : block data3 (53/64) (97/128) part3_14 = true := by
  decide +kernel

def part3_15 : List ℚ := [27/32, 7/8, 29/32, 15/16, 31/32]
theorem part3_15_ok : block data3 (31/32) (53/64) part3_15 = true := by
  decide +kernel

def part3_16 : List ℚ := [63/64, 1/1, 65/64, 33/32, 67/64]
theorem part3_16_ok : block data3 (67/64) (31/32) part3_16 = true := by
  decide +kernel

def part3_17 : List ℚ := [17/16, 35/32, 9/8, 19/16, 5/4]
theorem part3_17_ok : block data3 (5/4) (67/64) part3_17 = true := by
  decide +kernel

def part3_18 : List ℚ := [3/2, 7/4, 2/1, 5/2, 3/1]
theorem part3_18_ok : block data3 (3/1) (5/4) part3_18 = true := by
  decide +kernel

def knots3 :=
  part3_0 ++
  part3_1 ++
  part3_2 ++
  part3_3 ++
  part3_4 ++
  part3_5 ++
  part3_6 ++
  part3_7 ++
  part3_8 ++
  part3_9 ++
  part3_10 ++
  part3_11 ++
  part3_12 ++
  part3_13 ++
  part3_14 ++
  part3_15 ++
  part3_16 ++
  part3_17 ++
  part3_18 ++ []

end UniversalIonization.Certificate
