module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env110100100 : envelope.high.high.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env110100101 : envelope.high.high.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env11010010 : envelope.high.high.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.high.low env110100100 env110100101
private theorem env110100110 : envelope.high.high.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env110100111 : envelope.high.high.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env11010011 : envelope.high.high.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.high.high env110100110 env110100111
theorem env1101001 : envelope.high.high.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.high.low.high.low.low.high env11010010 env11010011
