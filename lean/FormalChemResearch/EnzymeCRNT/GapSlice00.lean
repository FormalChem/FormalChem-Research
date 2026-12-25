module

public import FormalChemResearch.EnzymeCRNT.GapData

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem gap_00000 : gap.low.low.low.low.low.nonneg = true := by decide +kernel
theorem gap_00001 : gap.low.low.low.low.high.nonneg = true := by decide +kernel
theorem gap_0000 : gap.low.low.low.low.nonneg = true := Tree.join gap.low.low.low.low gap_00000 gap_00001
theorem gap_00010 : gap.low.low.low.high.low.nonneg = true := by decide +kernel
theorem gap_00011 : gap.low.low.low.high.high.nonneg = true := by decide +kernel
theorem gap_0001 : gap.low.low.low.high.nonneg = true := Tree.join gap.low.low.low.high gap_00010 gap_00011
theorem gap_000 : gap.low.low.low.nonneg = true := Tree.join gap.low.low.low gap_0000 gap_0001
theorem gap_00100 : gap.low.low.high.low.low.nonneg = true := by decide +kernel
theorem gap_00101 : gap.low.low.high.low.high.nonneg = true := by decide +kernel
theorem gap_0010 : gap.low.low.high.low.nonneg = true := Tree.join gap.low.low.high.low gap_00100 gap_00101
theorem gap_00110 : gap.low.low.high.high.low.nonneg = true := by decide +kernel
theorem gap_00111 : gap.low.low.high.high.high.nonneg = true := by decide +kernel
theorem gap_0011 : gap.low.low.high.high.nonneg = true := Tree.join gap.low.low.high.high gap_00110 gap_00111
theorem gap_001 : gap.low.low.high.nonneg = true := Tree.join gap.low.low.high gap_0010 gap_0011
theorem gap_00 : gap.low.low.nonneg = true := Tree.join gap.low.low gap_000 gap_001
