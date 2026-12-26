module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101001000000 : envelope.high.low.high.low.low.high.low.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101001000001 : envelope.high.low.high.low.low.high.low.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100100000 : envelope.high.low.high.low.low.high.low.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low.low.low env101001000000 env101001000001
private theorem env101001000010 : envelope.high.low.high.low.low.high.low.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101001000011 : envelope.high.low.high.low.low.high.low.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10100100001 : envelope.high.low.high.low.low.high.low.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low.low.high env101001000010 env101001000011
private theorem env1010010000 : envelope.high.low.high.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low.low env10100100000 env10100100001
private theorem env101001000100 : envelope.high.low.high.low.low.high.low.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101001000101 : envelope.high.low.high.low.low.high.low.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10100100010 : envelope.high.low.high.low.low.high.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low.high.low env101001000100 env101001000101
private theorem env10100100011 : envelope.high.low.high.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010010001 : envelope.high.low.high.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low.high env10100100010 env10100100011
theorem env101001000 : envelope.high.low.high.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.high.low.low.low env1010010000 env1010010001
