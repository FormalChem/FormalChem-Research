module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10100101100 : envelope.high.low.high.low.low.high.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env10100101101 : envelope.high.low.high.low.low.high.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010010110 : envelope.high.low.high.low.low.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.high.low env10100101100 env10100101101
private theorem env10100101110 : envelope.high.low.high.low.low.high.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10100101111 : envelope.high.low.high.low.low.high.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010010111 : envelope.high.low.high.low.low.high.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.high.high env10100101110 env10100101111
theorem env101001011 : envelope.high.low.high.low.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.high.high env1010010110 env1010010111
