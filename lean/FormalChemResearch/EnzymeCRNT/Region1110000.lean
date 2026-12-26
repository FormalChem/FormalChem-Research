module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1110000000 : envelope.high.high.high.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env1110000001 : envelope.high.high.high.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env111000000 : envelope.high.high.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.low.low.low env1110000000 env1110000001
private theorem env111000001 : envelope.high.high.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env11100000 : envelope.high.high.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.low.low env111000000 env111000001
private theorem env111000010 : envelope.high.high.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env111000011 : envelope.high.high.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env11100001 : envelope.high.high.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.low.high env111000010 env111000011
theorem env1110000 : envelope.high.high.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.low env11100000 env11100001
