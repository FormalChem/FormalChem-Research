module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000011000 : envelope.high.low.high.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101000011001 : envelope.high.low.high.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10100001100 : envelope.high.low.high.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.high.low.low env101000011000 env101000011001
private theorem env10100001101 : envelope.high.low.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1010000110 : envelope.high.low.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.high.low env10100001100 env10100001101
private theorem env10100001110 : envelope.high.low.high.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10100001111 : envelope.high.low.high.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1010000111 : envelope.high.low.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.high.high env10100001110 env10100001111
theorem env101000011 : envelope.high.low.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.high env1010000110 env1010000111
