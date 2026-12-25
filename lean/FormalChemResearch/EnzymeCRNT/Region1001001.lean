module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1001001000 : envelope.high.low.low.high.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env1001001001 : envelope.high.low.low.high.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env100100100 : envelope.high.low.low.high.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.high.low.low env1001001000 env1001001001
private theorem env100100101 : envelope.high.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10010010 : envelope.high.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.high.low env100100100 env100100101
private theorem env100100110 : envelope.high.low.low.high.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env100100111 : envelope.high.low.low.high.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env10010011 : envelope.high.low.low.high.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.high.high env100100110 env100100111
theorem env1001001 : envelope.high.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.low.low.high env10010010 env10010011
