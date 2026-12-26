module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env11000000000 : envelope.high.high.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env11000000001 : envelope.high.high.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env1100000000 : envelope.high.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.low.low.low env11000000000 env11000000001
private theorem env1100000001 : envelope.high.high.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env110000000 : envelope.high.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.low.low env1100000000 env1100000001
private theorem env1100000010 : envelope.high.high.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env1100000011 : envelope.high.high.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env110000001 : envelope.high.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.low.high env1100000010 env1100000011
private theorem env11000000 : envelope.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.low env110000000 env110000001
private theorem env1100000100 : envelope.high.high.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env1100000101 : envelope.high.high.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env110000010 : envelope.high.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.high.low env1100000100 env1100000101
private theorem env110000011 : envelope.high.high.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11000001 : envelope.high.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low.high env110000010 env110000011
theorem env1100000 : envelope.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.low.low env11000000 env11000001
