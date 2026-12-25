module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env10100110100 : envelope.high.low.high.low.low.high.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env10100110101 : envelope.high.low.high.low.low.high.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010011010 : envelope.high.low.high.low.low.high.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.high.low env10100110100 env10100110101
private theorem env10100110110 : envelope.high.low.high.low.low.high.high.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10100110111 : envelope.high.low.high.low.low.high.high.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010011011 : envelope.high.low.high.low.low.high.high.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.high.high env10100110110 env10100110111
theorem env101001101 : envelope.high.low.high.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.high.low.high env1010011010 env1010011011
