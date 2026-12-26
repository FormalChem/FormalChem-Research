module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10011011100 : envelope.high.low.low.high.high.low.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10011011101 : envelope.high.low.low.high.high.low.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1001101110 : envelope.high.low.low.high.high.low.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.high.low env10011011100 env10011011101
private theorem env10011011110 : envelope.high.low.low.high.high.low.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10011011111 : envelope.high.low.low.high.high.low.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001101111 : envelope.high.low.low.high.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.high.high env10011011110 env10011011111
theorem env100110111 : envelope.high.low.low.high.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.high env1001101110 env1001101111
