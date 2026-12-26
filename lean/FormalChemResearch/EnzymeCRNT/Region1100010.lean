module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1100010000 : envelope.high.high.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env1100010001 : envelope.high.high.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env110001000 : envelope.high.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.low.low.low env1100010000 env1100010001
private theorem env110001001 : envelope.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env11000100 : envelope.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.low.low env110001000 env110001001
private theorem env110001010 : envelope.high.high.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env110001011 : envelope.high.high.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env11000101 : envelope.high.high.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.low.high env110001010 env110001011
theorem env1100010 : envelope.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.low.high.low env11000100 env11000101
