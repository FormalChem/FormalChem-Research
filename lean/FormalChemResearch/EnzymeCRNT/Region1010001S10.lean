module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000110000 : envelope.high.low.high.low.low.low.high.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101000110001 : envelope.high.low.high.low.low.low.high.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100011000 : envelope.high.low.high.low.low.low.high.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.low.low.low env101000110000 env101000110001
private theorem env10100011001 : envelope.high.low.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env1010001100 : envelope.high.low.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.low.low env10100011000 env10100011001
private theorem env10100011010 : envelope.high.low.high.low.low.low.high.high.low.high.low.nonneg = true := by decide +kernel
private theorem env10100011011 : envelope.high.low.high.low.low.low.high.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010001101 : envelope.high.low.high.low.low.low.high.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.low.high env10100011010 env10100011011
theorem env101000110 : envelope.high.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.high.low env1010001100 env1010001101
