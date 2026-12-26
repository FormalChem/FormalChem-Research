module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10010111100 : envelope.high.low.low.high.low.high.high.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10010111101 : envelope.high.low.low.high.low.high.high.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1001011110 : envelope.high.low.low.high.low.high.high.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.high.low env10010111100 env10010111101
private theorem env10010111110 : envelope.high.low.low.high.low.high.high.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10010111111 : envelope.high.low.low.high.low.high.high.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001011111 : envelope.high.low.low.high.low.high.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.high.high env10010111110 env10010111111
theorem env100101111 : envelope.high.low.low.high.low.high.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.high.high env1001011110 env1001011111
