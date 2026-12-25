module

public import FormalChemResearch.EnzymeCRNT.GapSlice00
public import FormalChemResearch.EnzymeCRNT.GapSlice01
public import FormalChemResearch.EnzymeCRNT.GapSlice10
public import FormalChemResearch.EnzymeCRNT.GapSlice11

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem gap_0 : gap.low.nonneg = true := Tree.join gap.low gap_00 gap_01
theorem gap_1 : gap.high.nonneg = true := Tree.join gap.high gap_10 gap_11

theorem gap_strict : gap.strict = true := by decide +kernel

theorem gap_check : gap.nonneg = true ∧ gap.strict = true :=
  ⟨Tree.join gap gap_0 gap_1,gap_strict⟩
