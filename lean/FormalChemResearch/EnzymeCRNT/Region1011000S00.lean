module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101100000000 : envelope.high.low.high.high.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101100000001 : envelope.high.low.high.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10110000000 : envelope.high.low.high.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low.low.low env101100000000 env101100000001
private theorem env101100000010 : envelope.high.low.high.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101100000011 : envelope.high.low.high.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10110000001 : envelope.high.low.high.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low.low.high env101100000010 env101100000011
private theorem env1011000000 : envelope.high.low.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low.low env10110000000 env10110000001
private theorem env101100000100 : envelope.high.low.high.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101100000101 : envelope.high.low.high.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10110000010 : envelope.high.low.high.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low.high.low env101100000100 env101100000101
private theorem env10110000011 : envelope.high.low.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1011000001 : envelope.high.low.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low.high env10110000010 env10110000011
theorem env101100000 : envelope.high.low.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.low env1011000000 env1011000001
