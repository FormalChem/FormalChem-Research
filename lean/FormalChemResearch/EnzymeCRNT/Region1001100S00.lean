module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100110000000 : envelope.high.low.low.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env100110000001 : envelope.high.low.low.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10011000000 : envelope.high.low.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low.low.low env100110000000 env100110000001
private theorem env100110000010 : envelope.high.low.low.high.high.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env100110000011 : envelope.high.low.low.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10011000001 : envelope.high.low.low.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low.low.high env100110000010 env100110000011
private theorem env1001100000 : envelope.high.low.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low.low env10011000000 env10011000001
private theorem env100110000100 : envelope.high.low.low.high.high.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env100110000101 : envelope.high.low.low.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10011000010 : envelope.high.low.low.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low.high.low env100110000100 env100110000101
private theorem env10011000011 : envelope.high.low.low.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1001100001 : envelope.high.low.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low.high env10011000010 env10011000011
theorem env100110000 : envelope.high.low.low.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.low env1001100000 env1001100001
