module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10010110100 : envelope.high.low.low.high.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10010110101 : envelope.high.low.low.high.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1001011010 : envelope.high.low.low.high.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.high.low env10010110100 env10010110101
private theorem env10010110110 : envelope.high.low.low.high.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10010110111 : envelope.high.low.low.high.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1001011011 : envelope.high.low.low.high.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.high.high env10010110110 env10010110111
theorem env100101101 : envelope.high.low.low.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.high.high.low.high env1001011010 env1001011011
