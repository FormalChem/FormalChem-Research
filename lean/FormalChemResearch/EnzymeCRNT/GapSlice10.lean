module

public import FormalChemResearch.EnzymeCRNT.GapData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem gap_10000 : gap.high.low.low.low.low.nonneg = true := by decide +kernel
theorem gap_10001 : gap.high.low.low.low.high.nonneg = true := by decide +kernel
theorem gap_1000 : gap.high.low.low.low.nonneg = true := Tree.join gap.high.low.low.low gap_10000 gap_10001
theorem gap_10010 : gap.high.low.low.high.low.nonneg = true := by decide +kernel
theorem gap_10011 : gap.high.low.low.high.high.nonneg = true := by decide +kernel
theorem gap_1001 : gap.high.low.low.high.nonneg = true := Tree.join gap.high.low.low.high gap_10010 gap_10011
theorem gap_100 : gap.high.low.low.nonneg = true := Tree.join gap.high.low.low gap_1000 gap_1001
theorem gap_10100 : gap.high.low.high.low.low.nonneg = true := by decide +kernel
theorem gap_10101 : gap.high.low.high.low.high.nonneg = true := by decide +kernel
theorem gap_1010 : gap.high.low.high.low.nonneg = true := Tree.join gap.high.low.high.low gap_10100 gap_10101
theorem gap_10110 : gap.high.low.high.high.low.nonneg = true := by decide +kernel
theorem gap_10111 : gap.high.low.high.high.high.nonneg = true := by decide +kernel
theorem gap_1011 : gap.high.low.high.high.nonneg = true := Tree.join gap.high.low.high.high gap_10110 gap_10111
theorem gap_101 : gap.high.low.high.nonneg = true := Tree.join gap.high.low.high gap_1010 gap_1011
theorem gap_10 : gap.high.low.nonneg = true := Tree.join gap.high.low gap_100 gap_101
