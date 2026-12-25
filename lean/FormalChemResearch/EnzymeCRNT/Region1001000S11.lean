module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100100011000 : envelope.high.low.low.high.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env100100011001 : envelope.high.low.low.high.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10010001100 : envelope.high.low.low.high.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.high.low.low env100100011000 env100100011001
private theorem env10010001101 : envelope.high.low.low.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env1001000110 : envelope.high.low.low.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.high.low env10010001100 env10010001101
private theorem env10010001110 : envelope.high.low.low.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env10010001111 : envelope.high.low.low.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env1001000111 : envelope.high.low.low.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.high.high env10010001110 env10010001111
theorem env100100011 : envelope.high.low.low.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.low.high.high env1001000110 env1001000111
