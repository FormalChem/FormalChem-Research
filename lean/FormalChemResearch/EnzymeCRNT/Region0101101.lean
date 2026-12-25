module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env010110100 : envelope.low.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env010110101 : envelope.low.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env01011010 : envelope.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.high.low env010110100 env010110101
private theorem env010110110 : envelope.low.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env010110111 : envelope.low.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env01011011 : envelope.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.high.high env010110110 env010110111
theorem env0101101 : envelope.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.low.high.low.high.high.low.high env01011010 env01011011
