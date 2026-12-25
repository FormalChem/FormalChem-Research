module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10011001100 : envelope.high.low.low.high.high.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10011001101 : envelope.high.low.low.high.high.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1001100110 : envelope.high.low.low.high.high.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.high.low env10011001100 env10011001101
private theorem env10011001110 : envelope.high.low.low.high.high.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10011001111 : envelope.high.low.low.high.high.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001100111 : envelope.high.low.low.high.high.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.high.high env10011001110 env10011001111
theorem env100110011 : envelope.high.low.low.high.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.high.high env1001100110 env1001100111
