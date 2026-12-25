module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000000000 : envelope.high.low.high.low.low.low.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101000000001 : envelope.high.low.high.low.low.low.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100000000 : envelope.high.low.high.low.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.low.low env101000000000 env101000000001
private theorem env101000000010 : envelope.high.low.high.low.low.low.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101000000011 : envelope.high.low.high.low.low.low.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10100000001 : envelope.high.low.high.low.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.low.high env101000000010 env101000000011
private theorem env1010000000 : envelope.high.low.high.low.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.low env10100000000 env10100000001
private theorem env101000000100 : envelope.high.low.high.low.low.low.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101000000101 : envelope.high.low.high.low.low.low.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10100000010 : envelope.high.low.high.low.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.high.low env101000000100 env101000000101
private theorem env101000000110 : envelope.high.low.high.low.low.low.low.low.low.high.high.low.nonneg = true := by decide +kernel
private theorem env101000000111 : envelope.high.low.high.low.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env10100000011 : envelope.high.low.high.low.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.high.high env101000000110 env101000000111
private theorem env1010000001 : envelope.high.low.high.low.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low.high env10100000010 env10100000011
theorem env101000000 : envelope.high.low.high.low.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.low env1010000000 env1010000001
