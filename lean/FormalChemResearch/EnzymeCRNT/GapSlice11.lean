module

public import FormalChemResearch.EnzymeCRNT.GapData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem gap_11000 : gap.high.high.low.low.low.nonneg = true := by decide +kernel
theorem gap_11001 : gap.high.high.low.low.high.nonneg = true := by decide +kernel
theorem gap_1100 : gap.high.high.low.low.nonneg = true := Tree.join gap.high.high.low.low gap_11000 gap_11001
theorem gap_11010 : gap.high.high.low.high.low.nonneg = true := by decide +kernel
theorem gap_11011 : gap.high.high.low.high.high.nonneg = true := by decide +kernel
theorem gap_1101 : gap.high.high.low.high.nonneg = true := Tree.join gap.high.high.low.high gap_11010 gap_11011
theorem gap_110 : gap.high.high.low.nonneg = true := Tree.join gap.high.high.low gap_1100 gap_1101
theorem gap_11100 : gap.high.high.high.low.low.nonneg = true := by decide +kernel
theorem gap_11101 : gap.high.high.high.low.high.nonneg = true := by decide +kernel
theorem gap_1110 : gap.high.high.high.low.nonneg = true := Tree.join gap.high.high.high.low gap_11100 gap_11101
theorem gap_11110 : gap.high.high.high.high.low.nonneg = true := by decide +kernel
theorem gap_11111 : gap.high.high.high.high.high.nonneg = true := by decide +kernel
theorem gap_1111 : gap.high.high.high.high.nonneg = true := Tree.join gap.high.high.high.high gap_11110 gap_11111
theorem gap_111 : gap.high.high.high.nonneg = true := Tree.join gap.high.high.high gap_1110 gap_1111
theorem gap_11 : gap.high.high.nonneg = true := Tree.join gap.high.high gap_110 gap_111
