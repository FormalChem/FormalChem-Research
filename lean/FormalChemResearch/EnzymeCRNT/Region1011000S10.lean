module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101100010000 : envelope.high.low.high.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101100010001 : envelope.high.low.high.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10110001000 : envelope.high.low.high.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.low.low.low env101100010000 env101100010001
private theorem env10110001001 : envelope.high.low.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1011000100 : envelope.high.low.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.low.low env10110001000 env10110001001
private theorem env10110001010 : envelope.high.low.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10110001011 : envelope.high.low.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1011000101 : envelope.high.low.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.low.high env10110001010 env10110001011
theorem env101100010 : envelope.high.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.low env1011000100 env1011000101
