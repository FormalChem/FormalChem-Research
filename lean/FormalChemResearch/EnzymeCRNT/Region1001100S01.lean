module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env100110001000 : envelope.high.low.low.high.high.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env100110001001 : envelope.high.low.low.high.high.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10011000100 : envelope.high.low.low.high.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.high.low.low env100110001000 env100110001001
private theorem env10011000101 : envelope.high.low.low.high.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env1001100010 : envelope.high.low.low.high.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.high.low env10011000100 env10011000101
private theorem env10011000110 : envelope.high.low.low.high.high.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env10011000111 : envelope.high.low.low.high.high.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1001100011 : envelope.high.low.low.high.high.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.high.high env10011000110 env10011000111
theorem env100110001 : envelope.high.low.low.high.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.low.high.high.low.low.low.high env1001100010 env1001100011
