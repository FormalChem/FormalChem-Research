module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env010101100 : envelope.low.high.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env010101101 : envelope.low.high.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env01010110 : envelope.low.high.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.high.low env010101100 env010101101
private theorem env010101110 : envelope.low.high.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env010101111 : envelope.low.high.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env01010111 : envelope.low.high.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.high.high env010101110 env010101111
theorem env0101011 : envelope.low.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.low.high.high env01010110 env01010111
