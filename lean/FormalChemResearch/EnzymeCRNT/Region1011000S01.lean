module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101100001000 : envelope.high.low.high.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101100001001 : envelope.high.low.high.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10110000100 : envelope.high.low.high.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.high.low.low env101100001000 env101100001001
private theorem env10110000101 : envelope.high.low.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1011000010 : envelope.high.low.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.high.low env10110000100 env10110000101
private theorem env10110000110 : envelope.high.low.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10110000111 : envelope.high.low.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1011000011 : envelope.high.low.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.high.high env10110000110 env10110000111
theorem env101100001 : envelope.high.low.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.low.high env1011000010 env1011000011
