module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110011000 : envelope.high.low.high.high.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10110011001 : envelope.high.low.high.high.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1011001100 : envelope.high.low.high.high.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.low.low env10110011000 env10110011001
private theorem env10110011010 : envelope.high.low.high.high.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10110011011 : envelope.high.low.high.high.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1011001101 : envelope.high.low.high.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.low.high env10110011010 env10110011011
theorem env101100110 : envelope.high.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.high.high.low env1011001100 env1011001101
