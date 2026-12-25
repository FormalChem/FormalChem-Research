module

public import FormalChemResearch.EnzymeCRNT.Product

public section
namespace FormalChemResearch.EnzymeCRNT.Certificate

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

private theorem env101000100000 : envelope.high.low.high.low.low.low.high.low.low.low.low.low.nonneg = true := by decide +kernel
private theorem env101000100001 : envelope.high.low.high.low.low.low.high.low.low.low.low.high.nonneg = true := by decide +kernel
private theorem env10100010000 : envelope.high.low.high.low.low.low.high.low.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low.low.low env101000100000 env101000100001
private theorem env101000100010 : envelope.high.low.high.low.low.low.high.low.low.low.high.low.nonneg = true := by decide +kernel
private theorem env101000100011 : envelope.high.low.high.low.low.low.high.low.low.low.high.high.nonneg = true := by decide +kernel
private theorem env10100010001 : envelope.high.low.high.low.low.low.high.low.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low.low.high env101000100010 env101000100011
private theorem env1010001000 : envelope.high.low.high.low.low.low.high.low.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low.low env10100010000 env10100010001
private theorem env101000100100 : envelope.high.low.high.low.low.low.high.low.low.high.low.low.nonneg = true := by decide +kernel
private theorem env101000100101 : envelope.high.low.high.low.low.low.high.low.low.high.low.high.nonneg = true := by decide +kernel
private theorem env10100010010 : envelope.high.low.high.low.low.low.high.low.low.high.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low.high.low env101000100100 env101000100101
private theorem env10100010011 : envelope.high.low.high.low.low.low.high.low.low.high.high.nonneg = true := by decide +kernel
private theorem env1010001001 : envelope.high.low.high.low.low.low.high.low.low.high.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low.high env10100010010 env10100010011
theorem env101000100 : envelope.high.low.high.low.low.low.high.low.low.nonneg = true :=
  Tree.join envelope.high.low.high.low.low.low.high.low.low env1010001000 env1010001001
