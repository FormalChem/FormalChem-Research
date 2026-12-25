module

public import FormalChemResearch.UniversalIonization.Blocks

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization.Certificate

def data2 : Data := ⟨2, 2297/2500, 8,
  [(367/10000, 131/25), (3/250, 193/20), (1/625, 269/20), (9/2500, 731/50), (21/10000, 97/5), (1/1000, 2373/100)]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def part2_0 : List ℚ := [1/16, 5/64, 3/32, 7/64, 1/8]
theorem part2_0_ok : block data2 (1/8) (0) part2_0 = true := by
  decide +kernel

def part2_1 : List ℚ := [9/64, 5/32, 11/64, 3/16, 13/64]
theorem part2_1_ok : block data2 (13/64) (1/8) part2_1 = true := by
  decide +kernel

def part2_2 : List ℚ := [7/32, 15/64, 1/4, 17/64, 35/128]
theorem part2_2_ok : block data2 (35/128) (13/64) part2_2 = true := by
  decide +kernel

def part2_3 : List ℚ := [9/32, 37/128, 19/64, 39/128, 5/16]
theorem part2_3_ok : block data2 (5/16) (35/128) part2_3 = true := by
  decide +kernel

def part2_4 : List ℚ := [41/128, 21/64, 11/32, 23/64, 3/8]
theorem part2_4_ok : block data2 (3/8) (5/16) part2_4 = true := by
  decide +kernel

def part2_5 : List ℚ := [25/64, 13/32, 7/16, 15/32, 31/64]
theorem part2_5_ok : block data2 (31/64) (3/8) part2_5 = true := by
  decide +kernel

def part2_6 : List ℚ := [1/2, 33/64, 17/32, 35/64, 9/16]
theorem part2_6_ok : block data2 (9/16) (31/64) part2_6 = true := by
  decide +kernel

def part2_7 : List ℚ := [37/64, 19/32, 39/64, 5/8, 21/32]
theorem part2_7_ok : block data2 (21/32) (9/16) part2_7 = true := by
  decide +kernel

def part2_8 : List ℚ := [11/16, 23/32, 3/4, 49/64, 25/32]
theorem part2_8_ok : block data2 (25/32) (21/32) part2_8 = true := by
  decide +kernel

def part2_9 : List ℚ := [51/64, 13/16, 53/64, 27/32, 55/64]
theorem part2_9_ok : block data2 (55/64) (25/32) part2_9 = true := by
  decide +kernel

def part2_10 : List ℚ := [7/8, 57/64, 29/32, 59/64, 15/16]
theorem part2_10_ok : block data2 (15/16) (55/64) part2_10 = true := by
  decide +kernel

def part2_11 : List ℚ := [61/64, 31/32, 63/64, 1/1, 65/64]
theorem part2_11_ok : block data2 (65/64) (15/16) part2_11 = true := by
  decide +kernel

def part2_12 : List ℚ := [33/32, 17/16, 35/32, 9/8, 37/32]
theorem part2_12_ok : block data2 (37/32) (65/64) part2_12 = true := by
  decide +kernel

def part2_13 : List ℚ := [75/64, 19/16, 77/64, 39/32, 79/64]
theorem part2_13_ok : block data2 (79/64) (37/32) part2_13 = true := by
  decide +kernel

def part2_14 : List ℚ := [5/4, 41/32, 21/16, 11/8, 3/2]
theorem part2_14_ok : block data2 (3/2) (79/64) part2_14 = true := by
  decide +kernel

def part2_15 : List ℚ := [7/4, 2/1, 5/2, 3/1]
theorem part2_15_ok : block data2 (3/1) (3/2) part2_15 = true := by
  decide +kernel

def knots2 :=
  part2_0 ++
  part2_1 ++
  part2_2 ++
  part2_3 ++
  part2_4 ++
  part2_5 ++
  part2_6 ++
  part2_7 ++
  part2_8 ++
  part2_9 ++
  part2_10 ++
  part2_11 ++
  part2_12 ++
  part2_13 ++
  part2_14 ++
  part2_15 ++ []

end UniversalIonization.Certificate
