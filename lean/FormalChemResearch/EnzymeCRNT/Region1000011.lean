module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env1000011000 : envelope.high.low.low.low.low.high.high.low.low.low.nonneg = true := by decide +kernel
private theorem env1000011001 : envelope.high.low.low.low.low.high.high.low.low.high.nonneg = true := by decide +kernel
private theorem env100001100 : envelope.high.low.low.low.low.high.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.high.low.low env1000011000 env1000011001
private theorem env100001101 : envelope.high.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env10000110 : envelope.high.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.high.low env100001100 env100001101
private theorem env100001110 : envelope.high.low.low.low.low.high.high.high.low.nonneg = true := by decide +kernel
private theorem env100001111 : envelope.high.low.low.low.low.high.high.high.high.nonneg = true := by decide +kernel
private theorem env10000111 : envelope.high.low.low.low.low.high.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.high.high env100001110 env100001111
theorem env1000011 : envelope.high.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.low.low.high.high env10000110 env10000111
