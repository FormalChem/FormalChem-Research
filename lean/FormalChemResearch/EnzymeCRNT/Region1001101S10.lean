module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10011011000 : envelope.high.low.low.high.high.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env10011011001 : envelope.high.low.low.high.high.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1001101100 : envelope.high.low.low.high.high.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.low.low env10011011000 env10011011001
private theorem env10011011010 : envelope.high.low.low.high.high.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10011011011 : envelope.high.low.low.high.high.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1001101101 : envelope.high.low.low.high.high.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.low.high env10011011010 env10011011011
theorem env100110110 : envelope.high.low.low.high.high.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.high.high.low env1001101100 env1001101101
