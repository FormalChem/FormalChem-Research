module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1100001000 : envelope.high.high.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env1100001001 : envelope.high.high.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env110000100 : envelope.high.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.high.low.low env1100001000 env1100001001
private theorem env110000101 : envelope.high.high.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11000010 : envelope.high.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.high.low env110000100 env110000101
private theorem env110000110 : envelope.high.high.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env110000111 : envelope.high.high.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env11000011 : envelope.high.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.high.high env110000110 env110000111
theorem env1100001 : envelope.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.high env11000010 env11000011
