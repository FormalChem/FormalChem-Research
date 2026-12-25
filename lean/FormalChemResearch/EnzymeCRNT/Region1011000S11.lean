module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10110001100 : envelope.high.low.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10110001101 : envelope.high.low.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1011000110 : envelope.high.low.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.high.low env10110001100 env10110001101
private theorem env10110001110 : envelope.high.low.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10110001111 : envelope.high.low.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1011000111 : envelope.high.low.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.high.high env10110001110 env10110001111
theorem env101100011 : envelope.high.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.high.low.low.low.high.high env1011000110 env1011000111
