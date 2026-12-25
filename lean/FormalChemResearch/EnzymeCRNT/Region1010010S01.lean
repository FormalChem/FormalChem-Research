module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101001001000 : envelope.high.low.high.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101001001001 : envelope.high.low.high.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10100100100 : envelope.high.low.high.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.high.low.low env101001001000 env101001001001
private theorem env10100100101 : envelope.high.low.high.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1010010010 : envelope.high.low.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.high.low env10100100100 env10100100101
private theorem env10100100110 : envelope.high.low.high.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10100100111 : envelope.high.low.high.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010010011 : envelope.high.low.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.high.high env10100100110 env10100100111
theorem env101001001 : envelope.high.low.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.high env1010010010 env1010010011
