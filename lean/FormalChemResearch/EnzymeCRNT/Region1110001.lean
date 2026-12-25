module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env111000100 : envelope.high.high.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env111000101 : envelope.high.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11100010 : envelope.high.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.high.low env111000100 env111000101
private theorem env111000110 : envelope.high.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env111000111 : envelope.high.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env11100011 : envelope.high.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.high.high env111000110 env111000111
theorem env1110001 : envelope.high.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.high.low.low.low.high env11100010 env11100011
