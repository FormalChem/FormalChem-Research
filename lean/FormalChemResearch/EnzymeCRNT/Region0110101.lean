module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env011010100 : envelope.low.high.high.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env011010101 : envelope.low.high.high.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01101010 : envelope.low.high.high.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.high.low env011010100 env011010101
private theorem env011010110 : envelope.low.high.high.low.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env011010111 : envelope.low.high.high.low.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01101011 : envelope.low.high.high.low.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.high.high env011010110 env011010111
theorem env0110101 : envelope.low.high.high.low.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.high.low.high.low.high env01101010 env01101011
