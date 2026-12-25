module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000001000 : envelope.high.low.high.low.low.low.low.low.high.low.low.low.nonneg = true := by decide +kernel
private theorem env101000001001 : envelope.high.low.high.low.low.low.low.low.high.low.low.high.nonneg = true := by decide +kernel
private theorem env10100000100 : envelope.high.low.high.low.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high.low.low env101000001000 env101000001001
private theorem env101000001010 : envelope.high.low.high.low.low.low.low.low.high.low.high.low.nonneg = true := by decide +kernel
private theorem env101000001011 : envelope.high.low.high.low.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env10100000101 : envelope.high.low.high.low.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high.low.high env101000001010 env101000001011
private theorem env1010000010 : envelope.high.low.high.low.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high.low env10100000100 env10100000101
private theorem env101000001100 : envelope.high.low.high.low.low.low.low.low.high.high.low.low.nonneg = true := by decide +kernel
private theorem env101000001101 : envelope.high.low.high.low.low.low.low.low.high.high.low.high.nonneg = true := by decide +kernel
private theorem env10100000110 : envelope.high.low.high.low.low.low.low.low.high.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high.high.low env101000001100 env101000001101
private theorem env10100000111 : envelope.high.low.high.low.low.low.low.low.high.high.high.nonneg = true := by decide +kernel
private theorem env1010000011 : envelope.high.low.high.low.low.low.low.low.high.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high.high env10100000110 env10100000111
theorem env101000001 : envelope.high.low.high.low.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.low.high env1010000010 env1010000011
