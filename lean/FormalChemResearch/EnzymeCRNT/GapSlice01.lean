module

public import FormalChemResearch.EnzymeCRNT.GapData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem gap_01000 : gap.low.high.low.low.low.nonneg = true := by decide +kernel
theorem gap_01001 : gap.low.high.low.low.high.nonneg = true := by decide +kernel
theorem gap_0100 : gap.low.high.low.low.nonneg = true := Tree.join gap.low.high.low.low gap_01000 gap_01001
theorem gap_01010 : gap.low.high.low.high.low.nonneg = true := by decide +kernel
theorem gap_01011 : gap.low.high.low.high.high.nonneg = true := by decide +kernel
theorem gap_0101 : gap.low.high.low.high.nonneg = true := Tree.join gap.low.high.low.high gap_01010 gap_01011
theorem gap_010 : gap.low.high.low.nonneg = true := Tree.join gap.low.high.low gap_0100 gap_0101
theorem gap_01100 : gap.low.high.high.low.low.nonneg = true := by decide +kernel
theorem gap_01101 : gap.low.high.high.low.high.nonneg = true := by decide +kernel
theorem gap_0110 : gap.low.high.high.low.nonneg = true := Tree.join gap.low.high.high.low gap_01100 gap_01101
theorem gap_01110 : gap.low.high.high.high.low.nonneg = true := by decide +kernel
theorem gap_01111 : gap.low.high.high.high.high.nonneg = true := by decide +kernel
theorem gap_0111 : gap.low.high.high.high.nonneg = true := Tree.join gap.low.high.high.high gap_01110 gap_01111
theorem gap_011 : gap.low.high.high.nonneg = true := Tree.join gap.low.high.high gap_0110 gap_0111
theorem gap_01 : gap.low.high.nonneg = true := Tree.join gap.low.high gap_010 gap_011
