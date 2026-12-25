module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101010001000 : envelope.high.low.high.low.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101010001001 : envelope.high.low.high.low.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10101000100 : envelope.high.low.high.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.high.low.low env101010001000 env101010001001
private theorem env10101000101 : envelope.high.low.high.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010100010 : envelope.high.low.high.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.high.low env10101000100 env10101000101
private theorem env10101000110 : envelope.high.low.high.low.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10101000111 : envelope.high.low.high.low.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010100011 : envelope.high.low.high.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.high.high env10101000110 env10101000111
theorem env101010001 : envelope.high.low.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.high.low.low.low.high env1010100010 env1010100011
