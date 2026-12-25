module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1101000000 : envelope.high.high.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env1101000001 : envelope.high.high.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env110100000 : envelope.high.high.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.low.low.low env1101000000 env1101000001
private theorem env110100001 : envelope.high.high.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11010000 : envelope.high.high.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.low.low env110100000 env110100001
private theorem env110100010 : envelope.high.high.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env110100011 : envelope.high.high.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11010001 : envelope.high.high.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.low.high env110100010 env110100011
theorem env1101000 : envelope.high.high.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.low env11010000 env11010001
