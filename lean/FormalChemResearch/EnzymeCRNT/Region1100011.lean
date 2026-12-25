module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110001100 : envelope.high.high.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env110001101 : envelope.high.high.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env11000110 : envelope.high.high.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.high.low env110001100 env110001101
private theorem env110001110 : envelope.high.high.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env110001111 : envelope.high.high.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env11000111 : envelope.high.high.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.high.high env110001110 env110001111
theorem env1100011 : envelope.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.high env11000110 env11000111
