module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000010000 : envelope.high.low.high.low.low.low.low.high.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101000010001 : envelope.high.low.high.low.low.low.low.high.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100001000 : envelope.high.low.high.low.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low.low.low env101000010000 env101000010001
private theorem env101000010010 : envelope.high.low.high.low.low.low.low.high.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101000010011 : envelope.high.low.high.low.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10100001001 : envelope.high.low.high.low.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low.low.high env101000010010 env101000010011
private theorem env1010000100 : envelope.high.low.high.low.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low.low env10100001000 env10100001001
private theorem env101000010100 : envelope.high.low.high.low.low.low.low.high.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101000010101 : envelope.high.low.high.low.low.low.low.high.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10100001010 : envelope.high.low.high.low.low.low.low.high.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low.high.low env101000010100 env101000010101
private theorem env10100001011 : envelope.high.low.high.low.low.low.low.high.low.high.high.nonneg = true := by decide +kernel
private theorem env1010000101 : envelope.high.low.high.low.low.low.low.high.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low.high env10100001010 env10100001011
theorem env101000010 : envelope.high.low.high.low.low.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.low.high.low env1010000100 env1010000101
