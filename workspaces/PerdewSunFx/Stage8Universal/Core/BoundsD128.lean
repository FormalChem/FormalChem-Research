import Stage8Universal.Core.GramLinesD128

namespace Stage8Universal.D128
open Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem ranges : (factors.all fun f => decide (f.weight ≤ 2^107) &&
    f.coeff.all fun c => decide (c.natAbs ≤ 2^73)) = true := by decide +kernel

theorem gramLines_eq :
    (List.range 128).map (fun i => gramLine 576 i (packedFactors 576 factors)) = gramLines := by
  have h0 := lines_0
  simp only [Nat.zero_add] at h0
  rw [show 128 = 112+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 112 = 96+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 96 = 80+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 80 = 64+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 64 = 48+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 48 = 32+16 by rfl, List.range_add, List.map_append, List.map_map]
  rw [show 32 = 16+16 by rfl, List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, gramLines, h0, lines_16, lines_32, lines_48, lines_64, lines_80, lines_96, lines_112, List.append_assoc]

end Stage8Universal.D128
