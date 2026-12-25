module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1100100000 : envelope.high.high.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env1100100001 : envelope.high.high.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env110010000 : envelope.high.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.low.low.low env1100100000 env1100100001
private theorem env110010001 : envelope.high.high.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11001000 : envelope.high.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.low.low env110010000 env110010001
private theorem env110010010 : envelope.high.high.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env110010011 : envelope.high.high.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11001001 : envelope.high.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.low.high env110010010 env110010011
theorem env1100100 : envelope.high.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.low.high.low.low env11001000 env11001001
